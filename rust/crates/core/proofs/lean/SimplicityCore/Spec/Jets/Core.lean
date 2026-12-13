import SimplicityCore.Spec.Jets.Ctx8
import SimplicityCore.Spec.Jets.Secp256k1Curve
import SimplicityCore.Spec.Jets.Window
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.StaticAnalysis

/-! Core Simplicity jet catalog, consensus costs, commitment roots, and denotational semantics. -/

namespace Simplicity

/-- Each family in the Core catalog fixes its input and output types and permitted widths. -/
inductive CoreJet : Ty → Ty → Type where
  | verify : CoreJet (.word 0) .unit
  | scalar {w i B} (op : WordJet w i B) : CoreJet (i.ty w) B
  | sha256Iv : CoreJet .unit (.word 8)
  | sha256Block : CoreJet (.prod (.word 8) (.word 9)) (.word 8)
  | window {A B} (op : WindowJet A B) : CoreJet A B
  | shift (op : ShiftJet) (v : WordWidth) : CoreJet (ShiftJet.input v op.withFill) v.bit.word
  | eq256 : CoreJet (.prod (.word 8) (.word 8)) (.word 0)
  | sha256Ctx8Init : CoreJet .unit ctx8Ty
  | sha256Ctx8Add (size : Ctx8AddSize) : CoreJet (.prod ctx8Ty (byteWord size.ctorIdx)) ctx8Ty
  | sha256Ctx8AddBuffer511 : CoreJet (.prod ctx8Ty buffer511Ty) ctx8Ty
  | sha256Ctx8Finalize : CoreJet ctx8Ty (.word 8)
  | tapdataInit : CoreJet .unit ctx8Ty
  | secp {A B} (op : SecpJet A B) : CoreJet A B
  | curve {A B} (op : CurveJet A B) : CoreJet A B

namespace CoreJet

abbrev add32 := scalar (.add .w32)
abbrev fullAdd32 := scalar (.fullAdd .w32)
abbrev eq32 := scalar (.eq .w32)
abbrev and32 := scalar (.and .w32)
abbrev or32 := scalar (.or .w32)
abbrev xor32 := scalar (.xor .w32)
abbrev ch32 := scalar (.ch .w32)
abbrev maj32 := scalar (.maj .w32)

def count : Nat := 368

private def arithIndex : WordWidth → Nat
  | .w8 => 0
  | .w16 => 1
  | .w32 => 2
  | .w64 => 3

private def logicIndex : BitWidth → Nat
  | .w1 => 0
  | .w8 => 1
  | .w16 => 2
  | .w32 => 3
  | .w64 => 4

-- The 32-bit entries of the original families retain their first eleven IDs.
private def arithId (base original : Nat) : WordWidth → Nat
  | .w32 => original
  | .w64 => base + 2
  | w => base + arithIndex w

private def logicId (base original : Nat) : BitWidth → Nat
  | .w32 => original
  | .w64 => base + 3
  | w => base + logicIndex w

def scalarId : {w : BitWidth} → {i : Inputs} → {B : Ty} → WordJet w i B → Nat
  | _, _, _, .add w => arithId 11 1 w
  | _, _, _, .fullAdd w => arithId 14 2 w
  | _, _, _, .eq w => logicId 102 3 w
  | _, _, _, .and w => logicId 108 4 w
  | _, _, _, .or w => logicId 112 5 w
  | _, _, _, .xor w => logicId 116 6 w
  | _, _, _, .ch w => logicId 129 7 w
  | _, _, _, .maj w => logicId 120 8 w
  | _, _, _, .subtract w => 17 + arithIndex w
  | _, _, _, .fullSubtract w => 21 + arithIndex w
  | _, _, _, .multiply w => 25 + arithIndex w
  | _, _, _, .fullMultiply w => 29 + arithIndex w
  | _, _, _, .divMod w => 33 + arithIndex w
  | _, _, _, .divide w => 37 + arithIndex w
  | _, _, _, .modulo w => 41 + arithIndex w
  | _, _, _, .divides w => 45 + arithIndex w
  | _, _, _, .negate w => 49 + arithIndex w
  | _, _, _, .increment w => 53 + arithIndex w
  | _, _, _, .fullIncrement w => 57 + arithIndex w
  | _, _, _, .decrement w => 61 + arithIndex w
  | _, _, _, .fullDecrement w => 65 + arithIndex w
  | _, _, _, .one w => 69 + arithIndex w
  | _, _, _, .isZero w => 73 + arithIndex w
  | _, _, _, .isOne w => 77 + arithIndex w
  | _, _, _, .le w => 81 + arithIndex w
  | _, _, _, .lt w => 85 + arithIndex w
  | _, _, _, .min w => 89 + arithIndex w
  | _, _, _, .max w => 93 + arithIndex w
  | _, _, _, .median w => 97 + arithIndex w
  | _, _, _, .divMod128_64 => 101
  | _, _, _, .parseLock => 106
  | _, _, _, .parseSequence => 107
  | _, _, _, .xorXor w => 124 + logicIndex w
  | _, _, _, .complement w => 133 + logicIndex w
  | _, _, _, .low w => 138 + logicIndex w
  | _, _, _, .high w => 143 + logicIndex w
  | _, _, _, .all w => 148 + arithIndex w
  | _, _, _, .some w => 152 + logicIndex w

-- Sizes and shift families follow catalog order.
-- Right extension skips the first four shapes because they take single-bit inputs.
def windowId : {A B : Ty} → WindowJet A B → Nat
  | _, _, .fullLeftShift s => 157 + s.ctorIdx
  | _, _, .fullRightShift s => 175 + s.ctorIdx
  | _, _, .leftmost s => 193 + s.ctorIdx
  | _, _, .rightmost s => 211 + s.ctorIdx
  | _, _, .leftPadLow s => 229 + s.ctorIdx
  | _, _, .leftPadHigh s => 239 + s.ctorIdx
  | _, _, .rightPadLow s => 249 + s.ctorIdx
  | _, _, .rightPadHigh s => 259 + s.ctorIdx
  | _, _, .leftExtend s => 269 + s.ctorIdx
  | _, _, .rightExtend s => 279 + (s.ctorIdx - 4)

@[simp] def id : {A B : Ty} → CoreJet A B → Nat
  | _, _, .verify => 0
  | _, _, .scalar op => scalarId op
  | _, _, .sha256Iv => 9
  | _, _, .sha256Block => 10
  | _, _, .window op => windowId op
  | _, _, .shift op v => 285 + 4 * op.ctorIdx + arithIndex v
  | _, _, .eq256 => 309
  | _, _, .sha256Ctx8Init => 310
  | _, _, .sha256Ctx8Add size => 311 + size.ctorIdx
  | _, _, .sha256Ctx8AddBuffer511 => 321
  | _, _, .sha256Ctx8Finalize => 322
  | _, _, .tapdataInit => 323
  | _, _, .secp op => 324 + op.ctorIdx
  | _, _, .curve op => 342 + op.ctorIdx

theorem scalarId_bounds {w i B} (op : WordJet w i B) :
    0 < scalarId op ∧ scalarId op < count := by
  cases op <;> try decide
  all_goals
    first
    | cases w <;> decide
    | rename_i v
      cases v <;> decide

theorem id_lt {A B : Ty} (j : CoreJet A B) : j.id < count := by
  cases j with
  | scalar op => exact (scalarId_bounds op).2
  | window op =>
    cases op
    all_goals
      rename_i s
      cases s <;> decide
  | shift op v => cases op <;> cases v <;> decide
  | sha256Ctx8Add size => cases size <;> decide
  | secp op => cases op <;> decide
  | curve op => cases op <;> decide
  | _ => decide

/-- Consensus data from `rust-simplicity/src/jet/init/core.rs`, indexed by jet ID.
Each jet determines its own input and output types. -/
structure Entry where
  {src tgt : Ty}
  jet : CoreJet src tgt
  cost : Nat
  root : BitVec 256

def catalog : List Entry := [
  ⟨.verify                  ,  44, 0xcdca2a05e52cefa59dc7a5b0dae22098fb896e3913bfdd446b594e1f9250783e#256⟩,
  ⟨.scalar (.add .w32)      ,  92, 0x4668cd55e8d1591953327014ec64c8e7d52b86b53e11c01457eaf2c3d3cebf9f#256⟩,
  ⟨.scalar (.fullAdd .w32)  ,  96, 0xa7afd040fcb0b2f27190781ae53a6cca00e9fe59531115c258ccb69d3be5a213#256⟩,
  ⟨.scalar (.eq .w32)       ,  74, 0xf5d6edc8b6164e125bbbef08c9e08a1e6fd492f5bdca6fdc8b5f5a6f05c5ab96#256⟩,
  ⟨.scalar (.and .w32)      ,  77, 0x13b02c4c60ae6ea491161649acf9a47a7025af847d5f581e6f1cccfb21d3001d#256⟩,
  ⟨.scalar (.or .w32)       ,  80, 0x3552383a57ffb48d63a0337af0dd6efab6b46c5de1720e420bdd1c82276bc9a9#256⟩,
  ⟨.scalar (.xor .w32)      ,  77, 0xd5ae2712edeaf676520fa3ba0f40bf4a1657437effbd9986d06ae81b29a4f98c#256⟩,
  ⟨.scalar (.ch .w32)       ,  69, 0xed93bef1f66e3a75e6120602ecee6740653e7bd46e07eb77144ef1bb2c9de53d#256⟩,
  ⟨.scalar (.maj .w32)      ,  73, 0x5554349b584f5c3872c7f4f257829e2ae822d823424ceb9598f08318586a8807#256⟩,
  ⟨.sha256Iv                ,  92, 0x12e4593751c9463b562503c140d78b3b757a1f4f16321d2862d325438538971b#256⟩,
  ⟨.sha256Block             , 765, 0x4535f3e1ab9f1b757a069137e1d5b1caad8e31f78dc5fbd0734649f940a7fc96#256⟩,
  ⟨.scalar (.add .w8)       ,  97, 0xdfa179adf4550b284873bf30123e0d4e54069b085834ce565815ef7e45784acb#256⟩,
  ⟨.scalar (.add .w16)      ,  80, 0x49425a86e20a676d8b87e3c1a9b8ea6ec75d859c12c51bcb7fa9f96912c349cf#256⟩,
  ⟨.scalar (.add .w64)      , 105, 0xbe2b7519303a67eea6b482950eda83435e1de8559c394a236222ff5bf089d346#256⟩,
  ⟨.scalar (.fullAdd .w8)   , 131, 0x4b9076b8c1ad56c9db6bb3baf593895446ce61c74f797eb8b230d205421c9617#256⟩,
  ⟨.scalar (.fullAdd .w16)  , 106, 0xc503b078dde399c63ac4a232bd2a329b04308c75eaec53a2f889b8df0d033472#256⟩,
  ⟨.scalar (.fullAdd .w64)  ,  93, 0x80a3ef6cdb84ae7c8dbcf3a1842484c098df6f19427a5a4adfe76cd5ff2836ca#256⟩,
  ⟨.scalar (.subtract .w8)  ,  96, 0x4f2117a0e81059ff0cd64d84886542e575ea8d6ec03108fd0b508b39208cd0ef#256⟩,
  ⟨.scalar (.subtract .w16) ,  93, 0x4e06ec31376222e25e27d0159dc1c0714a44ca6aacf9505caad280e973fb5cab#256⟩,
  ⟨.scalar (.subtract .w32) ,  87, 0xb9c0f36e7522a8d949050d516a05ce203a1f9a9e372fd263de38b0e903134198#256⟩,
  ⟨.scalar (.subtract .w64) , 125, 0x1cdb5c74add102f50f938ed886f496e5bab2755c3c484e8887903d2f6a57f3aa#256⟩,
  ⟨.scalar (.fullSubtract .w8), 106, 0x7e3dcfe456ae3c5c87debf047189c27482a4ff4e8cfd1f1730c87d2b7bff73ba#256⟩,
  ⟨.scalar (.fullSubtract .w16),  99, 0x40096152b54e74254555a65dccc629df57b979c84700545036fe190a6af3d38a#256⟩,
  ⟨.scalar (.fullSubtract .w32),  92, 0xe7930d6435a9680befb49db7d87c2f50afd46d98880ded50e5055fa309e1afca#256⟩,
  ⟨.scalar (.fullSubtract .w64), 109, 0xff281df8c42a3159d9ffa92516ca893e23b0eb938b4cb0b3f134468e9f4ebc46#256⟩,
  ⟨.scalar (.multiply .w8)  ,  79, 0x764cab71db9459a7696d944a50095b1aebdfd9284bdb7496a7b30241ccba3ece#256⟩,
  ⟨.scalar (.multiply .w16) ,  79, 0x75bd41f2d2b339f069bfdfd802d61e6ca8e3bad6fb6d95b672095b93345f047f#256⟩,
  ⟨.scalar (.multiply .w32) ,  78, 0x84cbe6ce8703799213877c1bd505c764343369002e502c43d97f3d57772d6c87#256⟩,
  ⟨.scalar (.multiply .w64) ,  72, 0x92987b801b92f679eb9613688444a1788750a8506e03a9218c21ecc72082dc6a#256⟩,
  ⟨.scalar (.fullMultiply .w8),  95, 0x7f46ee7284f39e734275a2509a0b737ed939115f0219a574d469cd30b819efe3#256⟩,
  ⟨.scalar (.fullMultiply .w16),  99, 0x09baff921e9f14d1208d1dd8264cf1f3b854c9af21f778b2b55a8a426dfe8928#256⟩,
  ⟨.scalar (.fullMultiply .w32),  87, 0x10c4b8c4c0acd97390f85cb3f5ffe36a292037c190eebab3e98934fe93b2ed90#256⟩,
  ⟨.scalar (.fullMultiply .w64), 103, 0x2db19dba90ef867b5a3e914b89fda2da637ca80c4267e1981837ee3c6fe3daf5#256⟩,
  ⟨.scalar (.divMod .w8)    ,  91, 0xd300244e480dd9741213e4cb0eba836d3059e778b8122f7890032673739c6a2c#256⟩,
  ⟨.scalar (.divMod .w16)   ,  92, 0x39bcb5c01dc1805c4919895cb59e8f3b41446717f7ff48fdc937dd038024a08a#256⟩,
  ⟨.scalar (.divMod .w32)   ,  90, 0xfb1202f4e8663a87f568992a185024c70b4f079fbe9530010f6db284218af6cd#256⟩,
  ⟨.scalar (.divMod .w64)   ,  82, 0x6764df5e2aa030326ee544c6e53ff38ef0b28517915eec65c72ea57a129828eb#256⟩,
  ⟨.scalar (.divide .w8)    ,  85, 0x40cd1dacea24669b6a589b61475474af31d14f8d4687708452d3df3730253126#256⟩,
  ⟨.scalar (.divide .w16)   ,  85, 0x52abfef179754c90f9a4260f323a8ca4951592902b8ecbd64ba42656fac05968#256⟩,
  ⟨.scalar (.divide .w32)   ,  82, 0x4a8ae53544e147ed022504237934cc254479bcf93de1e1974ddab3bb516e606c#256⟩,
  ⟨.scalar (.divide .w64)   ,  81, 0xd7025d05adfae66b4710d0ff1e87e82815573e9cb631b4c7d13d2f1be4dd26d2#256⟩,
  ⟨.scalar (.modulo .w8)    ,  85, 0x2c758a7c0f59e800e94f3dc5a001bf8ed9435f75a2d96930c57eaab0cd80af5c#256⟩,
  ⟨.scalar (.modulo .w16)   ,  85, 0xb6b87cfab67e5519f1c998da479437bb79e674f715e9a2e538eec5ec18e18ea5#256⟩,
  ⟨.scalar (.modulo .w32)   ,  81, 0x8d486e831654f38a32da35eb7bb655a6ed694dbfa058957d9f5cbfcc5792c65b#256⟩,
  ⟨.scalar (.modulo .w64)   ,  71, 0x14df20d93dfdefe2559bac50ed38193bd78bd63f929d86fb4f29a7c5af3242ad#256⟩,
  ⟨.scalar (.divides .w8)   ,  73, 0xa236bc3e5cf4d256408ba38c1eaee7369a9c402f74bcd1c802f9094fbf36803d#256⟩,
  ⟨.scalar (.divides .w16)  ,  84, 0x10bb18180eab5baddc165d0337c4ada088e157b1aa6783342a4520a324dd9d2b#256⟩,
  ⟨.scalar (.divides .w32)  ,  80, 0xf5e8e78c82769a48c9103e44ddb47f841d7693b0419e5e7da4e68b78b237a572#256⟩,
  ⟨.scalar (.divides .w64)  ,  67, 0x9ebd55fae418885eea04c3cdfff531b7d714d0594fa7da87eb6555d36b953db2#256⟩,
  ⟨.scalar (.negate .w8)    ,  69, 0xe81be0b15c671ab8df1f4869c57f111118cb668354975c6366ecb2b8bb7c15cf#256⟩,
  ⟨.scalar (.negate .w16)   ,  69, 0xe760ee4029c34f897406ffdea555848662e89c983e6070bd0272ad0fa342efa3#256⟩,
  ⟨.scalar (.negate .w32)   ,  56, 0x8495b74009ad07c9302a25ae56c3e9733f00c2baa410eac4a58e75db83af1d22#256⟩,
  ⟨.scalar (.negate .w64)   ,  56, 0x34e89faf345afd5e7b29001452fc5fc2e3783af7f2101643bd76706a6fc3f36a#256⟩,
  ⟨.scalar (.increment .w8) ,  69, 0x5f4e056ef4ed8d68bf911fc5cb69037ebf6c92217343a8905d38c432c183233c#256⟩,
  ⟨.scalar (.increment .w16),  56, 0x8677494939b27b86cb5a8c7f8172ad55509531c9b0e11e99757e296cc3c7c192#256⟩,
  ⟨.scalar (.increment .w32),  73, 0x6bdbab7cfc16c503363c2f077e02c335da406175d192fbef50c07fc279b3f40c#256⟩,
  ⟨.scalar (.increment .w64),  64, 0x20e75e717cb76d4695564f7c20221b7a0143138738f151aa195eb170ec13c049#256⟩,
  ⟨.scalar (.fullIncrement .w8),  73, 0x0bea242918f2dd1764777811e4442863935225b0f8b239c23752f9d85392a139#256⟩,
  ⟨.scalar (.fullIncrement .w16),  70, 0xa68eccdb9ead2926c3e45b4bae431cc466d58b8facc95a1b4844b912df5676df#256⟩,
  ⟨.scalar (.fullIncrement .w32),  57, 0xd0eb0e94a5c25713eb944cad4d701c6a968809bc1af903fdb11e6fad0bb31b10#256⟩,
  ⟨.scalar (.fullIncrement .w64),  68, 0xc003d2e9b0a510c2dd783e7d64eb87b33855d32990dfc286266e478da4e74791#256⟩,
  ⟨.scalar (.decrement .w8) ,  77, 0xe364f2e5c08ae0118ebe993e8b3c958c2bcc6062a33baab928c04b3ec932f51b#256⟩,
  ⟨.scalar (.decrement .w16),  58, 0x35fda38b672c3831d8ca11a4f3a9596222529eb1c15f8c705013977d7dfb5d8b#256⟩,
  ⟨.scalar (.decrement .w32),  57, 0x3b2b1939552284f614694ba18dce70cee476ff42dcd089e1a3c0a42bebd108f6#256⟩,
  ⟨.scalar (.decrement .w64),  79, 0x7ef7bdd35db685ae9905533735a2c7a7ccbc1708ae636f931b5ce026e5a17fed#256⟩,
  ⟨.scalar (.fullDecrement .w8),  68, 0xb41afe974eaa1182ac4610521e282781318ce295a3f23f0b876ae269673fb1df#256⟩,
  ⟨.scalar (.fullDecrement .w16),  60, 0xfba3c9786ea307f6d85434fda256248243a00bac9a5353b61ed39c6055b693b0#256⟩,
  ⟨.scalar (.fullDecrement .w32),  71, 0x623d21d0467922c001c5656861d0ddb860c0c9a86bd4cfdc37a14c1406e3446e#256⟩,
  ⟨.scalar (.fullDecrement .w64),  71, 0x148b3ee1f749ea0bfba763bee999a29677456eae9ef53ad878f8b61494f08f00#256⟩,
  ⟨.scalar (.one .w8)       ,  46, 0x3cc5f523d6a6355dc924ee0ac1f5fe2c521275e3aa9f21d31b082db2ac230d9d#256⟩,
  ⟨.scalar (.one .w16)      ,  45, 0x2e5e3d95e45316888e4f3709ef832b9fd9e15f30719bf55fc2e0e09a3657d882#256⟩,
  ⟨.scalar (.one .w32)      ,  45, 0x06426b853c1bcb338aedbe1f89a6d9b7a3da038cd00a447118369349669e2976#256⟩,
  ⟨.scalar (.one .w64)      ,  45, 0xab1d2cd99678da3c128d39ad9fe6ffa955c16e5ef2c25bb4318315596951f427#256⟩,
  ⟨.scalar (.isZero .w8)    ,  59, 0x8eff62084407e9afd540f318f66bcf31df1d42a5c161cae35a2948180ca2aa2e#256⟩,
  ⟨.scalar (.isZero .w16)   ,  52, 0x1ba7213b588be092b446599c2a60ff5467136a797599610bd7a5f17804e32a2c#256⟩,
  ⟨.scalar (.isZero .w32)   ,  58, 0x5ebf146693f0e2d2f9361b476dba34858b832d66facf713bfb32c3bb8db9eebf#256⟩,
  ⟨.scalar (.isZero .w64)   ,  68, 0x19ab9ac0cf42668219ba6cb897e487fe3680937fffa8d203511db75dbb10c7e5#256⟩,
  ⟨.scalar (.isOne .w8)     ,  47, 0xf6925491d34b37742cb08dec193ee5125f933cadcc232aedeedb572d1260ffd5#256⟩,
  ⟨.scalar (.isOne .w16)    ,  64, 0x1bd3a253db243fca45533799fe914838c38e3806b12bd7e85ca71207a88462b0#256⟩,
  ⟨.scalar (.isOne .w32)    ,  64, 0x78b1bae099ec9c59cbf4126251c1e96741b350d563bd74d54418ba78ebea25bf#256⟩,
  ⟨.scalar (.isOne .w64)    ,  66, 0x817b95a5395efbecbb8515a55b3ffe1a4d7bac6e23dbca54ad6066662f202b93#256⟩,
  ⟨.scalar (.le .w8)        ,  93, 0xaf29f6168ebdc09efbe0e639cb750b1205788f9021d666efcefe13f12f9671f0#256⟩,
  ⟨.scalar (.le .w16)       ,  83, 0x016705a7d7dce1afc63eab84203f5f42d6b6bbad75cee38cec5a515b5997489f#256⟩,
  ⟨.scalar (.le .w32)       ,  99, 0x5351fc5debe5b298ad7057e4a5a76a3b9c658acde7d1bb52e5889ca1e38f5efb#256⟩,
  ⟨.scalar (.le .w64)       ,  79, 0xae2de1e0cf730d1dcc96d7ccfe71168a240deaf804615a7ba920dc16fd6ea45f#256⟩,
  ⟨.scalar (.lt .w8)        ,  86, 0xdd94413b529c298c1696e9fb08e66767b3f8337ac02e44b068e94014f7c41f2a#256⟩,
  ⟨.scalar (.lt .w16)       ,  83, 0x04aca87e3e17f805a21cf2917aee9957b950b2db5d7ae5c826d4ac2ec97b5a52#256⟩,
  ⟨.scalar (.lt .w32)       ,  89, 0x23a0a5c197747e3a9579e90e0f22f84a29bfb5f07b84b59b26688a0cd59dfebd#256⟩,
  ⟨.scalar (.lt .w64)       ,  71, 0xd299901c7b5b3a59ffc8dd09545a323824b779a99b2d1a2f87452d9e4befaf30#256⟩,
  ⟨.scalar (.min .w8)       ,  78, 0x81d21e1281423881802c0e0c7d22bd34d26bd12a4c4f1b7068e7e183820848e9#256⟩,
  ⟨.scalar (.min .w16)      ,  83, 0x5fd0051edb3719a645b272a02108efbb3d9bc0f60621bf5a5babe116d555d578#256⟩,
  ⟨.scalar (.min .w32)      ,  96, 0xd80782a2b5d86ab6b9c9c3fb778a3473f600b185fe1925ee9fc2e8777ed26601#256⟩,
  ⟨.scalar (.min .w64)      ,  82, 0xc5c09d501338e9a512cf8976ca4b32b92480bef6aeb29d36d590d35bf9f9ece1#256⟩,
  ⟨.scalar (.max .w8)       ,  79, 0xb4bf93234022e860fe76c0b5360e8b36ff81ee6705b593acdf655ac6e6d7aeba#256⟩,
  ⟨.scalar (.max .w16)      ,  80, 0xaa5523746cabfaf5668e9e0737e56b06062251d7e80ab9b9106d8f172dc84dd6#256⟩,
  ⟨.scalar (.max .w32)      ,  70, 0x6922965d144345c913ecb30b5ed47e88dae35c1221f26aa92dd5a5f615dbdb53#256⟩,
  ⟨.scalar (.max .w64)      ,  75, 0x8a9be907b6a4c30abcc0f22d013074c2d56bb081f2621857d538cc97131e4409#256⟩,
  ⟨.scalar (.median .w8)    ,  77, 0xc3b4e0898a21bde94daed37a20adf90c8be5691a03b6a1e556385d42eb19022b#256⟩,
  ⟨.scalar (.median .w16)   ,  80, 0x17e2e87f0760f4fb3c9fd0bed000d73973ab60f5e6c2c1fab17f9b23ee6aca48#256⟩,
  ⟨.scalar (.median .w32)   ,  77, 0x1160ae8ea8d30f9a2233c48e731240f84493b828b55793e2f4042a1982ac26a5#256⟩,
  ⟨.scalar (.median .w64)   ,  89, 0xc87373649e7e4050bb73337e08eb5de45228ab86ad4e1f4191e5202aa6afa0c5#256⟩,
  ⟨.scalar .divMod128_64    , 169, 0x9a9443a2b541e29f272ffd567d1bf742d68ccbe9538a87291b0ca6381563ac2c#256⟩,
  ⟨.scalar (.eq .w1)        ,  63, 0x6549f986203a6497356e432b2aa160d6ee870b11190865bd36a47cb0470433a5#256⟩,
  ⟨.scalar (.eq .w8)        ,  76, 0xd752fa7f51473014ebb69e1e1d2c86d51148b6baa02137a48f62d57eaf8df1cd#256⟩,
  ⟨.scalar (.eq .w16)       ,  68, 0x0c5402b0adc8fc65701bb75b3254c835f8fec13081cd35e1328f2bd7dbd23fa6#256⟩,
  ⟨.scalar (.eq .w64)       ,  82, 0x1f93acb8092fa06deaf3c387f54a18ffeaa69a47a6f5caf4ae497e5cc2b36c43#256⟩,
  ⟨.scalar .parseLock       ,  82, 0x3db84535fa3d90ef0b581e22b61d2127844b2116e84f814a5cbac52df515f2d2#256⟩,
  ⟨.scalar .parseSequence   ,  93, 0x38b2533f5fede869baa1706983df4c89d62d5f90800b47eab21113311a5aaec9#256⟩,
  ⟨.scalar (.and .w1)       ,  77, 0x10684d0dd72cb0a826a863834e011f50fa0d558ba77d6b9f49a1ac22902a6ad0#256⟩,
  ⟨.scalar (.and .w8)       ,  98, 0x269a1b446266f8f4a4a38fa7e7e39182f1521436142badedf3aa63fb2f172d2f#256⟩,
  ⟨.scalar (.and .w16)      ,  83, 0x373c730fad3e8847991aa417d9f080ee1cb88a7f7206f3fa840b19507761fb23#256⟩,
  ⟨.scalar (.and .w64)      ,  78, 0x92185535d4505407dea3c8a60826ede64a8fbb3db486d56f642d217c29cbd795#256⟩,
  ⟨.scalar (.or .w1)        ,  56, 0xc465964369fca2097f83530c87bcbc90c306579d9f3bfeddf4a172a4ea0b58ec#256⟩,
  ⟨.scalar (.or .w8)        ,  81, 0x79efbdcb537bebcb188d1116b78a109bffbc2a6ce3d1f870154a7956091b342f#256⟩,
  ⟨.scalar (.or .w16)       ,  78, 0x5a985e043b85273b90f90e20f82b75323351cf2a4e62a7f9cb2f0596402e9e28#256⟩,
  ⟨.scalar (.or .w64)       ,  71, 0x51a173dadca01ac6f62e75d5cd3522f09fde62b11513e068422852a49167b606#256⟩,
  ⟨.scalar (.xor .w1)       ,  60, 0x8c4e4e6ebf4630b29b5a57ea79f0c9af6bff54c4d2d769bf51594774a52b99c9#256⟩,
  ⟨.scalar (.xor .w8)       ,  80, 0x4ab14a814a39528a80fdb430589ba450104b9c7209aa2fe285cd60c09043114a#256⟩,
  ⟨.scalar (.xor .w16)      ,  73, 0xd9f0af3fe3fd247c1df34a252713b2e933a945a56719487f8ed7f563ea861ab5#256⟩,
  ⟨.scalar (.xor .w64)      ,  68, 0xc4df1ccf333edebdd40dea9a0e6cbb830631e83a94bb779fe6007bc6cb53a544#256⟩,
  ⟨.scalar (.maj .w1)       ,  54, 0x0e6fb40fe31a3a526b44cf0b7c7936c777cbba8965a7255232a7cf53a922885a#256⟩,
  ⟨.scalar (.maj .w8)       ,  64, 0xba47a399dc9435e18e080a4e18af7c657fd39f7ce7d6052e46902311b078d585#256⟩,
  ⟨.scalar (.maj .w16)      ,  85, 0x38669ce5e1e171475400731beeb60bcafad66604c93940160cd7128835559342#256⟩,
  ⟨.scalar (.maj .w64)      ,  79, 0x734903baefb71d5ea41648ff43eee69894e063b388ea422f96aede193ceab839#256⟩,
  ⟨.scalar (.xorXor .w1)    ,  50, 0x18b9446a4166a3fee2bcb2545bb90118dcf0e8f886a1076d4c3860060cde1a51#256⟩,
  ⟨.scalar (.xorXor .w8)    ,  86, 0xe06d694c5b407ddad7aa1f880716bcb70acdba7585ca40099a0a0a61f3ad2db5#256⟩,
  ⟨.scalar (.xorXor .w16)   ,  82, 0x946cde872e30e6509daff405f0e0fefe275547b40eb20384afe9a86360fc80ef#256⟩,
  ⟨.scalar (.xorXor .w32)   ,  82, 0x6527df67a50d148db4fc8feec784556499a8c7f0fa7d28e6278e997f4959be39#256⟩,
  ⟨.scalar (.xorXor .w64)   ,  80, 0xf162f9e65663a69ac5f92a5eb52c0332392edd1ed1ba355e6f19406eabe3f6ed#256⟩,
  ⟨.scalar (.ch .w1)        ,  50, 0x73b2a981d721986f8cded697e06305d45854102dff20c0e5b98ae176232ff25b#256⟩,
  ⟨.scalar (.ch .w8)        ,  86, 0xc707ca723e24f6b25bf394a99a4d75e81379b4678438ac789dee188edcce75fa#256⟩,
  ⟨.scalar (.ch .w16)       ,  83, 0x78de465e61d9a50f78252ff4ab23c9e63ae68c769d36661271207dc693f469b4#256⟩,
  ⟨.scalar (.ch .w64)       ,  78, 0xced0079b0bd1cc00209a7cbc23f13dfd202808f0f5257d8a50ac543e64ee3a05#256⟩,
  ⟨.scalar (.complement .w1),  51, 0x1bcfae13d5d237a0bb9b1d7532047462b27690de5cac0e201929896457934060#256⟩,
  ⟨.scalar (.complement .w8),  62, 0x954b70dcec539e6b67dffec53cf24a669939608b223f5f8b6d129daa48ca1cf0#256⟩,
  ⟨.scalar (.complement .w16),  86, 0x81ad4d2c3d16bf340af3886d355cc5bd1d5967e16ace924f19ecf7d486d6c7e9#256⟩,
  ⟨.scalar (.complement .w32),  58, 0x13742c1804a96e6c039528bfd03b8cf2b462526bb181a3d8b432f99ac4f5a7ef#256⟩,
  ⟨.scalar (.complement .w64),  64, 0x65b7bd093639c56da285cefa2d0464645e14dd13642f34957d4737bd52fac588#256⟩,
  ⟨.scalar (.low .w1)       ,  40, 0xfe6214f967156dcde6dd49fdc55efb865069feabfff0fe931dba853134eed130#256⟩,
  ⟨.scalar (.low .w8)       ,  45, 0xcd1a8558ef99a32260217a7649ff5140da69da700672690b27917b07d7c14c67#256⟩,
  ⟨.scalar (.low .w16)      ,  60, 0x7493cf698a4882e5c3579d06518e7eca2b8428f62e2b513802abe622170c20fe#256⟩,
  ⟨.scalar (.low .w32)      ,  52, 0x362d66a4f0aeb96584a567578271b1f7bbfcc2de0dcf95796b6f7a826b2a8af7#256⟩,
  ⟨.scalar (.low .w64)      ,  50, 0x973323bc2b92e42804d2e4f58b86f65b56f91deeb4810eab8a1deda9697a0872#256⟩,
  ⟨.scalar (.high .w1)      ,  42, 0xb109cf1cce35f7e9b649671a9b45dbc24099a713aeb9a89cc4cf6ef6ed8b308b#256⟩,
  ⟨.scalar (.high .w8)      ,  59, 0xcbd78d50af7799855adc4903dbbefc1345d51484f03d3c755caaa5caa97d4a14#256⟩,
  ⟨.scalar (.high .w16)     ,  50, 0x035dadd9d7bf74336445e71ddc4d820224ff7e38e0b8d52bec9729b572b531f9#256⟩,
  ⟨.scalar (.high .w32)     ,  64, 0xc5f1df0d64a2737a631b3aae8f260e8b8dc1957bd092911b91d2078ad21e418a#256⟩,
  ⟨.scalar (.high .w64)     ,  52, 0xa312633e0a2305e69b3f341d91d683dd94196a2f9005c9b1872a2c15ad46cf17#256⟩,
  ⟨.scalar (.all .w8)       ,  50, 0x4637f40e5f4726b00570765ac794e29ed1bb2655ffc412b2dc41258e41aac624#256⟩,
  ⟨.scalar (.all .w16)      ,  60, 0x24f482a513d33362015d28df4bb6c3ee08ab8afbbd25571f0ea89d8caba31404#256⟩,
  ⟨.scalar (.all .w32)      ,  62, 0xa716522d0f3787c8b4d507647f1f807b67f320d6eb67b84b609cec1d2f12218a#256⟩,
  ⟨.scalar (.all .w64)      ,  63, 0x7aeefe2ece24bab37c6e5430eed419fcd5f037912d1770cb7d6520dce525291a#256⟩,
  ⟨.scalar (.some .w1)      ,  60, 0x15ca4e4b82c2f91b9a792992cdc1b292ab86a2d2939c9a64b50be60bda6ab4ca#256⟩,
  ⟨.scalar (.some .w8)      ,  57, 0x33afb9c6454e590ec13ed75e1b7d9c3a3de6752bcc7c1d4cb363fa51828bcb74#256⟩,
  ⟨.scalar (.some .w16)     ,  52, 0xa9dfbbeab59df72a45fc3fc7ac581ec8da713f2f8103f787aa1cee4e0ba64866#256⟩,
  ⟨.scalar (.some .w32)     ,  49, 0x4633a397742ef482be2fa3fb6410ec79c373836569fbbcb1f948ec32487378b7#256⟩,
  ⟨.scalar (.some .w64)     ,  62, 0x1dc245ac6f5b422bd1886ef5144c4dc72c9673155966076cd839681d9ec7f8f5#256⟩,
  ⟨.window (.fullLeftShift .w8_1),  60, 0x9bfa48b7ad510091ba60854462d859efd1a2aa18731b5f0c9e2ba4d89d3aa843#256⟩,
  ⟨.window (.fullLeftShift .w8_2),  64, 0x797c208701b2a4e1049e83d695f554b984f5db28215255587c37342151b7241d#256⟩,
  ⟨.window (.fullLeftShift .w8_4),  72, 0x37bdac91538f2219cb89df0ef9f197cd68031f2767e894f001c26fff5eeb58cd#256⟩,
  ⟨.window (.fullLeftShift .w16_1),  76, 0xb366a816922fc455010fe88a5f6a5cf2cea917e12bd140ae6d43b641e57f42b3#256⟩,
  ⟨.window (.fullLeftShift .w16_2),  59, 0x27960d0df2fbbc38993d86fb8f0cd2c3434edb11048213c1411893ca9933b2ee#256⟩,
  ⟨.window (.fullLeftShift .w16_4),  68, 0x655137bec5c0368f29bc992c88421a15985640397b617fc48d33210fc0053ad1#256⟩,
  ⟨.window (.fullLeftShift .w16_8),  68, 0x168f576aa56ea47e070646e78896beb2498b1ae6b1ff9c786270e95565841929#256⟩,
  ⟨.window (.fullLeftShift .w32_1),  58, 0xd7cd522449118e8100a7662f4df039f8caebf433eb039edc42e8823792ccea8a#256⟩,
  ⟨.window (.fullLeftShift .w32_2),  73, 0x13063d62938329311fb7dabb15c3fe58c28876830097ecc6bfdd480be1988146#256⟩,
  ⟨.window (.fullLeftShift .w32_4),  59, 0x25a1b5dde5db284e8a8821267c26530114bbe671cfafb44a60d7502767db782e#256⟩,
  ⟨.window (.fullLeftShift .w32_8),  60, 0xce5470afbfadbfba68f9b2d5b0645a4408be6f85a69c7f09d096455368048764#256⟩,
  ⟨.window (.fullLeftShift .w32_16),  52, 0x8bd80d4d2f8b2246c12315c42841b4e40a71ae76966a08954d666b8632867437#256⟩,
  ⟨.window (.fullLeftShift .w64_1),  74, 0x051f360586c379ac2ce399cbeb687e7753b15d7303dd316cbd123012087cc66f#256⟩,
  ⟨.window (.fullLeftShift .w64_2),  70, 0x34bb51626b1d6b897abc155d034fe0663a0ec0fd8f640e5fe1bf3cb7670a2925#256⟩,
  ⟨.window (.fullLeftShift .w64_4),  66, 0x94b73dadc3eeeb2ee4a4d444dd0f72ac306201f2ffcf714b8ebe7982744c0c7e#256⟩,
  ⟨.window (.fullLeftShift .w64_8),  68, 0x0ef714757ecf11ca3c73ce25ef24ee7295dd4171cc16287fe6971bd67b478b46#256⟩,
  ⟨.window (.fullLeftShift .w64_16),  69, 0xb248be4dfcb88c5d89b1ca6186a041e902b4c8a62bb16e09fe15616e0e3abd6d#256⟩,
  ⟨.window (.fullLeftShift .w64_32),  73, 0x9dac8cd7fd8b48889e55c5aa12fe97b729febc041a9fff44c4d9b6f1e07eb442#256⟩,
  ⟨.window (.fullRightShift .w8_1),  59, 0x5669dbfcc633ec0bdf59e22f03ed4b64192095f5df20ffc12dd90d7cda11374f#256⟩,
  ⟨.window (.fullRightShift .w8_2),  49, 0x1f94436109df52b345fa3a89ac2a49edc9d285f21f45ed11d775f7f7f39d3e8f#256⟩,
  ⟨.window (.fullRightShift .w8_4),  51, 0x714698a27684b5baa6b6480ee3b257cbb7cdab7472f371a6270618c0ab12908b#256⟩,
  ⟨.window (.fullRightShift .w16_1),  55, 0x7ebe0c66c3c7dc16a5469e9179098417ac5f20a39cc41ac382fb1dbd98e8e30f#256⟩,
  ⟨.window (.fullRightShift .w16_2),  60, 0x8db0c21619c62d63d4c27bfcf647d709ce37bed05718e93e4515e29ef3730cf4#256⟩,
  ⟨.window (.fullRightShift .w16_4),  64, 0x5c74b13206317917e070e5fc1c82f4c5c2fbe9f31b812946ba230d8c94d40616#256⟩,
  ⟨.window (.fullRightShift .w16_8),  55, 0x1105818ac948d7bb634707e69dbf1f679058a13d35fac2a64df97262f242b63b#256⟩,
  ⟨.window (.fullRightShift .w32_1),  49, 0x9b42c8f33bc5750e2a83aadbf29cc7fcb950fe5a40aa0ec52452e533f825a115#256⟩,
  ⟨.window (.fullRightShift .w32_2),  66, 0x57fb1c03c2eb17f623478734fd6937f9e3ef027c1560038fa60669051789e368#256⟩,
  ⟨.window (.fullRightShift .w32_4),  49, 0x8582cdfa74ef466b8127b19788134593998e496900b38f0f3d375818d673451e#256⟩,
  ⟨.window (.fullRightShift .w32_8),  66, 0xd905932ebfca2a38619d807e28ff2e0d3be08a260676d257efa040c305aadc33#256⟩,
  ⟨.window (.fullRightShift .w32_16),  48, 0x0ae5659c2fa7579478ebd57c4c98aee777015645b284318164fcbd3065fc873c#256⟩,
  ⟨.window (.fullRightShift .w64_1),  60, 0x3c15209b99d2845e225e14e1e9e5e6a4878bc8cea3f9f36b8b535ac683e29d00#256⟩,
  ⟨.window (.fullRightShift .w64_2),  76, 0x7ec2dd65c9e013e3e4ce90fbeb3fb1c78ccc5d2a7d26d8af77f99de84cf72973#256⟩,
  ⟨.window (.fullRightShift .w64_4),  56, 0x05464a3335afbb09d046828a922c4da0eceeb10977e46801c93cdd668f22ee63#256⟩,
  ⟨.window (.fullRightShift .w64_8),  68, 0x70172e1a6948bf40120e68fb8b4b23bc355a12002ccc1db647c89b12d10ec506#256⟩,
  ⟨.window (.fullRightShift .w64_16),  73, 0x0285257b090d8da128ef64a80c8d16fdc3bf5ce50fcd56fec5f90255d9c8df47#256⟩,
  ⟨.window (.fullRightShift .w64_32),  73, 0x356f7dd46ba33f84b06672fde9a2972e80f3ea965ae8bc0bff67aa2f69f10b56#256⟩,
  ⟨.window (.leftmost .w8_1)     ,  54, 0x2865efd42983cbe3f816373ab8a882f18317194dc1aba38da0304b8c144b1da4#256⟩,
  ⟨.window (.leftmost .w8_2)     ,  71, 0x51964cb07405a8d23d2187741a9ed304bcb469d9ac9f5d9255825cfda3da07c0#256⟩,
  ⟨.window (.leftmost .w8_4)     ,  65, 0x883c94f8a26cdab7bc5cd631e52255a85ef6e070766457f6321e2ccb119d9b2b#256⟩,
  ⟨.window (.leftmost .w16_1)    ,  68, 0x5bff4cb5587605d5fd059d7733490d7dd22d278b599e06d3b5db6d79f3c923bd#256⟩,
  ⟨.window (.leftmost .w16_2)    ,  58, 0x536db486b12227e5b09d6febd2776b1abbc6749996aa783ed7e537446bbf151b#256⟩,
  ⟨.window (.leftmost .w16_4)    ,  51, 0xf2321367496d1a77eea05e95e3b807d3ba5f05136ce0912ae717c83a0261b2e1#256⟩,
  ⟨.window (.leftmost .w16_8)    ,  62, 0x24148ef30ad43ebec563728322c3ce1179aed7a78216d799888bf18b39570671#256⟩,
  ⟨.window (.leftmost .w32_1)    ,  53, 0xb92e15ec5da07ee8ed397cb9f60a4c5da83862931a907359d27caeb60e60ef8a#256⟩,
  ⟨.window (.leftmost .w32_2)    ,  62, 0xb75b31c559123d3d6335985932b8b1b2664ee597afb15fd1a499d007cff2755c#256⟩,
  ⟨.window (.leftmost .w32_4)    ,  61, 0xcb757e471e9d9a40771dd1cf3c1bf5d23c17ed68cdbdb22dada17a73a7b407b2#256⟩,
  ⟨.window (.leftmost .w32_8)    ,  60, 0xbfc534b49e06006e19f3b68e0a02391c149f9a34f43ee36b9f1d79a79c9a9e4d#256⟩,
  ⟨.window (.leftmost .w32_16)   ,  63, 0xadb027b2065673585326c01c3be2faeb386349e29009b6576ee53a855512cc67#256⟩,
  ⟨.window (.leftmost .w64_1)    ,  65, 0x1b1d4e92384b8b159ba0d806558b5494e3614eede03c946ceaf141f36f01c79b#256⟩,
  ⟨.window (.leftmost .w64_2)    ,  61, 0x839ecfa318705c253d0c52ff27b90464923d8c0e55a82c0d162402397f365378#256⟩,
  ⟨.window (.leftmost .w64_4)    ,  80, 0x02bd1645d575f04b3cbbaa6d8ca986ef1c8cd0ffe1658903939db764562a2647#256⟩,
  ⟨.window (.leftmost .w64_8)    ,  54, 0x3558b31b3b6e8f9a288fdc72f24602be0558191071a54a99fa03a02534f88005#256⟩,
  ⟨.window (.leftmost .w64_16)   ,  62, 0x0debdc1aa043303442e18fe03d8a99d2be6bb8a8691aba19566259e36760f7f9#256⟩,
  ⟨.window (.leftmost .w64_32)   ,  77, 0x929197a9642861a77bd66258051197be86ff08e628e30f7efcbd2c4dfecf9bdd#256⟩,
  ⟨.window (.rightmost .w8_1)    ,  65, 0x0876fcd4698591f3319101574ce153fcdfe94f581aac5e75f3cd7446df56f3c7#256⟩,
  ⟨.window (.rightmost .w8_2)    ,  63, 0xb9f7b290afe7f189e32aebf2cc4ddca96bb00764c7be2887dce054d09e38c353#256⟩,
  ⟨.window (.rightmost .w8_4)    ,  56, 0xf28e9af5af4c9cca4b43cc6adf9d9d8d169c87c5559f9f3ccac8f2352b629f18#256⟩,
  ⟨.window (.rightmost .w16_1)   ,  70, 0x3f3c4346871742265e87f001b46de7d198751b34faa18018de60c8468d9b98a4#256⟩,
  ⟨.window (.rightmost .w16_2)   ,  65, 0xc18b9fdd340a267ac16d4f39ee75435652aaca525650b51a458798048e627d51#256⟩,
  ⟨.window (.rightmost .w16_4)   ,  72, 0xc6c53fa71e230cf0585158f470588bac5c518f84f9fc238652f175fb6ea18c11#256⟩,
  ⟨.window (.rightmost .w16_8)   ,  69, 0xee769c1cc8a3fdd1838fc9f0490ce70393fd91ba3cbd4abd08649fb9c44311bd#256⟩,
  ⟨.window (.rightmost .w32_1)   ,  70, 0x1c442369fb81f611d328010b864bccb7f35ed477dfa3855574c13564cdbdb860#256⟩,
  ⟨.window (.rightmost .w32_2)   ,  74, 0x00b8815ad7423dd58cb98be82cad26675c3bf54a0bedbade3464b4fe5a4e8ce6#256⟩,
  ⟨.window (.rightmost .w32_4)   ,  57, 0x84fa5a54f7729f9d68994beab93ae79b8c4a10d5b7ae9727aa1716e57d033b74#256⟩,
  ⟨.window (.rightmost .w32_8)   ,  55, 0x7d3805d3c78c4eea91e3d35efdd47eedd421af84d21910329332a0b5487fab63#256⟩,
  ⟨.window (.rightmost .w32_16)  ,  56, 0xadd2c3390d9af7c24a159a37d69d4484d2c24a2cb5b0eb2d3c493d9812acfd74#256⟩,
  ⟨.window (.rightmost .w64_1)   ,  61, 0xd3b164c5dc66cc7ef9234fede4dc7f0da5cd71c1c1d4cad60fb4ec573e2b8a75#256⟩,
  ⟨.window (.rightmost .w64_2)   ,  65, 0x9cd4a98bbdb8a33585c00f47d6adab7af54286fb8ae60f723011fb84c0ee78f9#256⟩,
  ⟨.window (.rightmost .w64_4)   ,  57, 0xe265552a24fbcdec0583d7183e48ebc2ff6d316557bac5915c03cb2335d23295#256⟩,
  ⟨.window (.rightmost .w64_8)   ,  49, 0x98cd95f95d46641b049e77bf90eea598adf29ee500e6507287548bb1cdaf784d#256⟩,
  ⟨.window (.rightmost .w64_16)  ,  63, 0xeae43478f9f2f452efac15eee60f8b5253d80a2d32129b4e5ba38300ad9852fd#256⟩,
  ⟨.window (.rightmost .w64_32)  ,  64, 0x7f2420ae5b0f5a3f6f2e60b61f8a415c088b94b21c1a62a3fdaac749dbdf4c71#256⟩,
  ⟨.window (.leftPadLow .w1_8)   ,  48, 0xf66cd7a42b320f97c19f2d5416cde087253a27912965d55b65712ad809b83cfd#256⟩,
  ⟨.window (.leftPadLow .w1_16)  ,  59, 0xddd0153ef312f28d642cd94cb36f329775b00da88fccc4cea1bae89bad13be6b#256⟩,
  ⟨.window (.leftPadLow .w1_32)  ,  47, 0xbc9d311435467bc08b1008e547aa7a07e83b15146861a9e9b5413be31b82b6b5#256⟩,
  ⟨.window (.leftPadLow .w1_64)  ,  46, 0x8bc62f9360894e48a4732c95769c8faae9568f9de8e8a200836bd4e50b02cd84#256⟩,
  ⟨.window (.leftPadLow .w8_16)  ,  56, 0x2a516a793f97c45feaebb1cc961a156d8035492879789d6edc9b57e72f11e5b5#256⟩,
  ⟨.window (.leftPadLow .w8_32)  ,  75, 0x1aa2e4d04bd69055123dd6aafe27f5f7f47c3b3090c3a8272973fe2f75165a5d#256⟩,
  ⟨.window (.leftPadLow .w8_64)  , 116, 0xb652e0aedd0f4f66f6a1cd4bebf875ff7bbb2dd99b065b2db5b5b5905361614d#256⟩,
  ⟨.window (.leftPadLow .w16_32) ,  65, 0x4ffd6cb3402305821dd89970d722d1c13f1ff7739fd5f34ba16c73653b044718#256⟩,
  ⟨.window (.leftPadLow .w16_64) ,  68, 0xbe3eb85c5f199153fb1c46135c04facfdbc6f1b78c2bb7ae75f155bc3ea08a8b#256⟩,
  ⟨.window (.leftPadLow .w32_64) ,  62, 0xa33a07b9bcf945f64f072b8b9c914839a585bfa9f3425b147754ab55a8ba6c0f#256⟩,
  ⟨.window (.leftPadHigh .w1_8)  ,  73, 0x9a1bad3d8ab900303da202f0f449f0b7e6795c2a7c121718800ac40c87d82729#256⟩,
  ⟨.window (.leftPadHigh .w1_16) , 106, 0x56fdf54f1fcd19825e7c3b790615c1d3fe82886c747bc4875987f50516945fb3#256⟩,
  ⟨.window (.leftPadHigh .w1_32) , 220, 0xdb33059abe2d432d67f42b1e942756dca6cde63785e5bd430dc8f4aefc31b8df#256⟩,
  ⟨.window (.leftPadHigh .w1_64) , 302, 0x1d669c1fa5fd3ef66eb4aef6186e3ec136ee758410df3edebb31bf26d4562051#256⟩,
  ⟨.window (.leftPadHigh .w8_16) ,  65, 0x752e29f2fe2becc3f66290fe44e1aeb3784180dd905e19624e195f216c07c57c#256⟩,
  ⟨.window (.leftPadHigh .w8_32) , 105, 0xbee88f1c8c30634c6e95cacc0e9add49413221fdabbd8d4c0accf1cae2d2a778#256⟩,
  ⟨.window (.leftPadHigh .w8_64) , 113, 0x392387f6dc04bfc54dd4a28119c81d15d7a5809bbf62fcc27dc55cf82e9e5ee6#256⟩,
  ⟨.window (.leftPadHigh .w16_32),  71, 0x0545c4b58f004a21e7f129a4c05189971714caa2d91d1dfd5fad3e6324499428#256⟩,
  ⟨.window (.leftPadHigh .w16_64),  82, 0x1c61d03d493bbd05822259d1730a8d7a5f55b0ba2a9391a6c8881eb47504affd#256⟩,
  ⟨.window (.leftPadHigh .w32_64),  69, 0x3920cc4b33baf7efa5caf9e78001446706f6e4e8265674057eed871778089e94#256⟩,
  ⟨.window (.rightPadLow .w1_8)  ,  48, 0x9340398bcc8ea83ec840be729dbb8b81207824ee875d158259d6dad20a83930c#256⟩,
  ⟨.window (.rightPadLow .w1_16) ,  60, 0x052a6499c93ee6bc1ae657f85fd4d4fe677abcee540d134033542e9ab60a63dd#256⟩,
  ⟨.window (.rightPadLow .w1_32) ,  47, 0x5b70d428960e95cc40d51846f53a4d0a35c9015d1500b6bc849b72835e2bd440#256⟩,
  ⟨.window (.rightPadLow .w1_64) ,  57, 0x44efeb87ca2ad7fd4b73f16307c7f05902656f35090fb0a4326c648988ae1d39#256⟩,
  ⟨.window (.rightPadLow .w8_16) ,  62, 0x096b25c3c8415f04d8832743eb2f8456d5f0a644913d3ec59d34f4552501fa20#256⟩,
  ⟨.window (.rightPadLow .w8_32) ,  69, 0xfc7f5722a62aa22018cc81cd00a9326c7fe9c63abce2bda4c0e66a3f47c67c53#256⟩,
  ⟨.window (.rightPadLow .w8_64) ,  98, 0xa5bb7d5efca0e48d9d80c5027115b485781051e0ef46e4d608317a1c4261bc46#256⟩,
  ⟨.window (.rightPadLow .w16_32),  62, 0x6f201027cc75980230a070859c3e380236a1cb10e61a01aa1f6d231d15142f25#256⟩,
  ⟨.window (.rightPadLow .w16_64),  98, 0xb86e1f0bfec65598d0a3d1ec960305b96745673e1b16bf327a71680583d71d90#256⟩,
  ⟨.window (.rightPadLow .w32_64),  74, 0x693e28101e04fda43b97e611f0fe98000e14302e5dcd6ed65eee42e34014242f#256⟩,
  ⟨.window (.rightPadHigh .w1_8) ,  73, 0x2844bdfd6aba29df03f93aa6aeb21c064028db05ff77d8d91cfdcdefb190c5bd#256⟩,
  ⟨.window (.rightPadHigh .w1_16), 114, 0x288158b1c910877b7eea3dfcf2b2b788922808b6d6fa75f8967719048b141249#256⟩,
  ⟨.window (.rightPadHigh .w1_32), 220, 0xee2ad77f668d3d6a2e68506e4904cf50a08460e1d2b86a81e14e41f8da4cddf2#256⟩,
  ⟨.window (.rightPadHigh .w1_64), 313, 0x3d6a7fe69a11642aced6842b89aa1bb8413e399063cc16786af7c033dad58b95#256⟩,
  ⟨.window (.rightPadHigh .w8_16),  75, 0x6f2d96c95413ca9aa8cc550f2573e1669956d607692cf1ca6dc76d2f2b4a3ac8#256⟩,
  ⟨.window (.rightPadHigh .w8_32),  81, 0xdf2c7f929900a44901e6ff65276a951aeb95df250b139714d4195404d77898ed#256⟩,
  ⟨.window (.rightPadHigh .w8_64), 118, 0x79c01da3e60b9c6935ce3e1598b17840af82dcb0ddc63aef4a06e7f9ca5d2741#256⟩,
  ⟨.window (.rightPadHigh .w16_32),  66, 0x2b6abc38321a7c542fb16974621ced80880db519bb486093426e8ce18e0169b1#256⟩,
  ⟨.window (.rightPadHigh .w16_64),  81, 0xad90d8ffa57450b3b5e9096225349ed8f072e1017293f392ef854e0319abc934#256⟩,
  ⟨.window (.rightPadHigh .w32_64),  62, 0xb432e5321ae1714ce19529d85f24ff8987910ebcf015f87f15bbed55f0a0e892#256⟩,
  ⟨.window (.leftExtend .w1_8)   ,  46, 0x3bca3397b83c27f36316f8b8b303350afe8ba0078f77f1d42a9b7892b2a4dbee#256⟩,
  ⟨.window (.leftExtend .w1_16)  ,  50, 0x8c87d756d14bd3d9a78690812912b89429c0171a41103a58c6e9f225141a0222#256⟩,
  ⟨.window (.leftExtend .w1_32)  ,  48, 0xc8f154d46d2e7895da1b33c2b315e6d4d4851ddee28aef8b707090616bc7eea0#256⟩,
  ⟨.window (.leftExtend .w1_64)  ,  49, 0xa3404df68cc920754c6e1847207db3845d11c74909d07ca82ad1f1cc67bf3a9b#256⟩,
  ⟨.window (.leftExtend .w8_16)  ,  58, 0x9a57c96af5714896b724de45eb9fe97d73697de62e8dad7871eb58f581a011bb#256⟩,
  ⟨.window (.leftExtend .w8_32)  ,  86, 0xd624bd4040763cb13ccad498f53d38c112f192956826dafec9ac9165792b347a#256⟩,
  ⟨.window (.leftExtend .w8_64)  ,  98, 0x9dc4a2054d5d26342ac590b667f1b01df54fd0cdaa405ef8cbb76fd8f9b00ee5#256⟩,
  ⟨.window (.leftExtend .w16_32) ,  72, 0x289997fba1fae7ec1c4531c50bbf8671b897139bdd3aad97a37639574a047c80#256⟩,
  ⟨.window (.leftExtend .w16_64) ,  69, 0x5dff21f6e6124775c578eaf4855c0b0164f7879b1760f9027cb50f7b5acb4918#256⟩,
  ⟨.window (.leftExtend .w32_64) ,  69, 0x42cbeb01fe7a3a6dd3311db3365f91e5c118c7e41f03aae7b283de6bb9053e6b#256⟩,
  ⟨.window (.rightExtend .w8_16) ,  63, 0x8106d58a8066ee6e15e55ca52cb7afd8e3277587bfd7dec0be37d406742a3931#256⟩,
  ⟨.window (.rightExtend .w8_32) ,  69, 0xdfa4bafa432a5338d374deb6b724b7f6eae55861fe731d43048aa304d1f7f9a2#256⟩,
  ⟨.window (.rightExtend .w8_64) , 141, 0x620a37038b6fa127495f0b46496f6435dd2dad7ef0c0fd2cd65f54dc185e997b#256⟩,
  ⟨.window (.rightExtend .w16_32),  73, 0xdbf18d87a7892139a388e9a983c48992ac35a84556ee0defc1dadf0c5f471a26#256⟩,
  ⟨.window (.rightExtend .w16_64),  70, 0xd011acc794e3c4789accd0d5fe4997d334d91f0831a1eb3504b4cb2ddf4797af#256⟩,
  ⟨.window (.rightExtend .w32_64),  62, 0xa5aa5db1e535e7232ad36dafba6d5a200d54eb853b75dc70a594ed64aa6bd9ab#256⟩,
  ⟨.shift .leftShift .w8         ,  72, 0x832f636e63446cefba8df3a46efbb36159c18854567768adc9b8db8a07492a58#256⟩,
  ⟨.shift .leftShift .w16        , 109, 0x37ac638721ab097a9602ba4dc92e19b5a185b2329f1aa600cb9c15615a0081f8#256⟩,
  ⟨.shift .leftShift .w32        ,  79, 0x8e3c473b2867f15473b3632dbfdd99775551ef5f9dba475e9cf090758070f0bf#256⟩,
  ⟨.shift .leftShift .w64        ,  70, 0x5049f404d173299a3aee04cbc2462cb34c8069c1b6db7fed0e388ff6d467a086#256⟩,
  ⟨.shift .leftShiftWith .w8     , 104, 0xb1ac9c682358c45babf4069556fe6e375b4554de9e10c591c148398447ac180e#256⟩,
  ⟨.shift .leftShiftWith .w16    ,  72, 0xe64762b1c5e6144a7181eaaf4dd9d9b3aa43aad955158198ee2090ebd9e4bb0d#256⟩,
  ⟨.shift .leftShiftWith .w32    ,  87, 0x6476ba8995f83b5ee1ebc22cb416f558157f2e57699a5caf84291ff3fc1483c1#256⟩,
  ⟨.shift .leftShiftWith .w64    ,  97, 0x06b8fe67cfc586322397af024fde2911f7ae87a06abc6c593093409715691c19#256⟩,
  ⟨.shift .rightShift .w8        ,  63, 0x4b2b1aa2ef732173170d621a38deb261e473c07c558b055a25a86e4e321afc04#256⟩,
  ⟨.shift .rightShift .w16       ,  60, 0xcd57a3d3ab2d92d4f08655043a8b8bb6738981fae6da0134b4dedace5f008860#256⟩,
  ⟨.shift .rightShift .w32       ,  69, 0xd6b326b1a32357a332807d3fa1b156c28b1622f738def12681467f349bd3494b#256⟩,
  ⟨.shift .rightShift .w64       ,  68, 0xb2095f2d47335d5f98c85434a2faf5b0f75cf899012a34bbcd0a14cbedb61107#256⟩,
  ⟨.shift .rightShiftWith .w8    ,  71, 0x141be47e967b2fd7c7126c5adf2dfe47315bbc1053bbe605b38898dbed49f227#256⟩,
  ⟨.shift .rightShiftWith .w16   ,  83, 0x14b7768547b3d3f47ee5c2b80d9bdae2aec1f9c6594ed3127b12645adcf59754#256⟩,
  ⟨.shift .rightShiftWith .w32   ,  78, 0x327b6e98a6fd340c60cf83aa649933114cb8d84f590e01213a2610012b4607ea#256⟩,
  ⟨.shift .rightShiftWith .w64   ,  72, 0x062fa74af3476e59387be08e6949a00543bc84a2b689ea39ad6eed7f756785d4#256⟩,
  ⟨.shift .leftRotate .w8        ,  66, 0x1aaec9f3b75d89f82a6498458c4483cb9a78448905f3bb39fc083f14ddccdc9b#256⟩,
  ⟨.shift .leftRotate .w16       ,  88, 0x8a12ff6a4bf23715dd3b766b9967c7158bf3ed74b3dce730affcf46616478ecb#256⟩,
  ⟨.shift .leftRotate .w32       ,  62, 0x2fcb52172fd49c36217deae0c23714321f69f5f13f6e94b2bdfe4b7488697fd5#256⟩,
  ⟨.shift .leftRotate .w64       ,  68, 0x72ccd6c4e5fdf68ad33b6d58fb372be4f1b80eef701f9db7e5ed859b96b36209#256⟩,
  ⟨.shift .rightRotate .w8       ,  72, 0x7265a30c2e836e65544aba911b64d18fa69b176545856c77c4f0d76fc3f58351#256⟩,
  ⟨.shift .rightRotate .w16      ,  67, 0x482ea7e1214501d93c9ad16fa8b97bf5b384fc2b54789b8cd9e784ccd0eb9d57#256⟩,
  ⟨.shift .rightRotate .w32      ,  77, 0x0941b6eeea9af8195b028afc0bd2a534218bf90d1a0e373d747418540b726d73#256⟩,
  ⟨.shift .rightRotate .w64      ,  64, 0x444dbbc3dd2a11a5c7b0439fdba99ac74a11b8eeb2db301e243ea89122907152#256⟩,
  ⟨.eq256                        , 188, 0x260e1d136dd744fcb0507a2d277027a7724354eb176b2fbf31c6c7d7fb3ecd6f#256⟩,
  ⟨.sha256Ctx8Init               ,  123, 0x635f6405848685c011febd41faac874bbbf5b24d5fb12fedbcb6cbff95a0f366#256⟩,
  ⟨.sha256Ctx8Add .b1            ,  664, 0x9a4711b8c5690e587e5f79e68d6eca047458aa63b8bc9ee568086a4a1b56d834#256⟩,
  ⟨.sha256Ctx8Add .b2            ,  674, 0x7d69138f1c942bee2fdf600ce44b36ff97839dc2bbdafbd5fab4dfbc3c976f29#256⟩,
  ⟨.sha256Ctx8Add .b4            ,  656, 0x95da32993f5c7d0083064cdff1bec3b936c638337adec547487af232d69fdf65#256⟩,
  ⟨.sha256Ctx8Add .b8            ,  694, 0xc26b28afe5e866d84616814d1a13fb8630b9e84e5d781556c6d8236efb45dff9#256⟩,
  ⟨.sha256Ctx8Add .b16           ,  781, 0xe0845475ebb90140fa4e01af8a9435991ad87af98c08aece110e99cbcecdee79#256⟩,
  ⟨.sha256Ctx8Add .b32           ,  928, 0xd57b67b174e78e38f9bca8e07add61c753e2c156d8e9832aa662045500f51a80#256⟩,
  ⟨.sha256Ctx8Add .b64           , 1220, 0x52e53ec5770f9be4069aeefcb21322b13ab6e3941fdc2c85f4b41be67d38ea7e#256⟩,
  ⟨.sha256Ctx8Add .b128          , 1778, 0x1cb1db8a055b3197acf0f08ce9c635add695b60f234b18e0b323c937b0385aea#256⟩,
  ⟨.sha256Ctx8Add .b256          , 2894, 0x4f5c29d53686c06062b38324f8aff17ec556a295ff098b10e705dd22e13bc3c9#256⟩,
  ⟨.sha256Ctx8Add .b512          , 5161, 0x4acb163aa48f09d5f26d2b2ab188a6c6b6c4aedf23c919001c02ee15b337a96e#256⟩,
  ⟨.sha256Ctx8AddBuffer511       , 5137, 0xad69904648a8238d00d85163fce81963a0047ab582be97a41400655979cfdd28#256⟩,
  ⟨.sha256Ctx8Finalize           ,  833, 0x8e45bdc387d4edfa733525f3ab19e42b58ecb1b5f6dccf94edbf59958ae3e116#256⟩,
  ⟨.tapdataInit                  , 1233, 0xa4d022ef5cf467bca0325e463fcace7cbdd64ff8f71c5c7f63e60784aa0ac486#256⟩,
  ⟨.secp .feNormalize           ,   656, 0xec0c3dd9c528636478bec0e160e50ad9bf452c5b6f84e940e16584eb085ace38#256⟩,
  ⟨.secp .feNegate              ,   541, 0xd437ea00339880b383d85fb2aeaf201bbe8ffc83705062f9c968590d5db337f6#256⟩,
  ⟨.secp .feAdd                 ,   777, 0xa6c90e02fde4ee6eef666737492e14afc8762504974af5d5472bb9433ad2d294#256⟩,
  ⟨.secp .feSquare              ,   570, 0xb904772d74a185b828eb154728d249c5084711e9a1832b89caf2af59f960e118#256⟩,
  ⟨.secp .feMultiply            ,   813, 0x506b9319c17a14a9469d462761a3303ab47ddb3a3079fba34073aa554216a388#256⟩,
  ⟨.secp .feMultiplyBeta        ,   607, 0x6e180eeabe8422b79968e711dd00a4b6578bb275bef47fe5ff968f1472d76f2a#256⟩,
  ⟨.secp .feInvert              ,  3237, 0x7c4abace33c72b3be1fd0ee39fc6cb3ee5c8f11ef21998c0602b5215aa2a75c2#256⟩,
  ⟨.secp .feSquareRoot          , 10162, 0x16fb9acebe8b5b87f2ea7db6aa3a2af88ca2b58f02cdc87e7ce6be0c1ffce014#256⟩,
  ⟨.secp .feIsZero              ,   277, 0xb0b74d8651ff557ca96044dd97281338a8f7d3acb3847d03acbf3d32d96fae55#256⟩,
  ⟨.secp .feIsOdd               ,   313, 0x30f5171f58f1089d5dcfb6e6683f5ade984c0799763ca7383f75df1ca0813efe#256⟩,
  ⟨.secp .scalarNormalize       ,   500, 0x4633180ea02c4df7819d3d54a401734f965b31acc784054ebfb7316816b029ec#256⟩,
  ⟨.secp .scalarNegate          ,   516, 0x1dbf8b491ec665803f633330d3ffb0e781e67c1801ac9d49bbf43589abf782bf#256⟩,
  ⟨.secp .scalarAdd             ,   778, 0x11ddbebaebf42180a0b7eddffdc48ec7511330fb3315fa65d58aff66b9caf2d4#256⟩,
  ⟨.secp .scalarSquare          ,   571, 0x8a279e6f613aa9e934f2f2a343c0d3291c3670e297ddae20529e825069efea0e#256⟩,
  ⟨.secp .scalarMultiply        ,   793, 0x4a61672acec4887756de1db60421a12b901a858a6ee6352e559d4ce5973352be#256⟩,
  ⟨.secp .scalarMultiplyLambda  ,   567, 0x49ea9c3fb1d8ff52d2db03469fdfe850503fddeb45e16d26e8928add25870e91#256⟩,
  ⟨.secp .scalarInvert          ,  3178, 0xa6392725bb2dadbb1e76df2dec57df55c3fcc5773b62218aec55a75e14f3d60d#256⟩,
  ⟨.secp .scalarIsZero          ,   271, 0xf75eda06ce6af09fae37db4e6225e6a8ac86a23637627d626409190ff3b39d90#256⟩,
  ⟨.curve .gejInfinity           ,   765, 0xaafb9380d61a7f147846806b2cc374fbe82dd1aed485b98a0f164b3a54c2c0b0#256⟩,
  ⟨.curve .gejRescale            ,  2011, 0x2977d953ef7a1156cec6db2dc292541275cbc82fb829fd671b972e89ebed0c24#256⟩,
  ⟨.curve .gejNormalize          ,  4184, 0xec597d17e2efb6d2a002d50e677527d3d4a2907a119d68f12284b9a1b0d2303a#256⟩,
  ⟨.curve .gejNegate             ,  1549, 0x01bd1a351fb8164c813d916d077749996b7db118d31586ca9d75e7563518f454#256⟩,
  ⟨.curve .geNegate              ,  1071, 0x3d2c8de4c7015fd3132695fd66dfcf0f1778c79185268e9fae7789da538eca59#256⟩,
  ⟨.curve .gejDouble             ,  1862, 0x23e978f34154119bdefc5d13fcfd0a34a75e3726d6cb25813370ad7d9de5e133#256⟩,
  ⟨.curve .gejAdd                ,  3000, 0x45ba7f3d1e1e6d349fcf86987b0e7f7ace662e82201d350260454e2ffeecb54d#256⟩,
  ⟨.curve .gejGeAddEx            ,  2860, 0xc3d7347ffe2d9c839aac567e2998e016af394e2a1929314b52e31eed678e30bf#256⟩,
  ⟨.curve .gejGeAdd              ,  2609, 0xf1160b6f5ee2c582e49566e6c386b38094abc1a7182d33a1501fa2aaf00af3ea#256⟩,
  ⟨.curve .gejIsInfinity         ,   701, 0xdb495fd13142e9b33763fc6d48d2fb0e71b0d9d99bd726f47ad13fc5560670a2#256⟩,
  ⟨.curve .gejEquiv              ,  2376, 0xb94b2aac73a67f44958599134de230179e9d6bb647fd0611158aaba70b73e400#256⟩,
  ⟨.curve .gejGeEquiv            ,  1823, 0x27c29969139f8d57edc9895c30403df015c50ce721c381fb197c0c0403f1db0c#256⟩,
  ⟨.curve .gejXEquiv             ,  1103, 0xf9f189fc00b61f72f10baaa21bcd88e5d22e0aa9b7509ae162a183a4b664a4af#256⟩,
  ⟨.curve .gejYIsOdd             ,  3702, 0x9eb6e4535fb69bf609916599f1345ad7735da3f3948d0686908e44f45b2ff60c#256⟩,
  ⟨.curve .gejIsOnCurve          ,  1039, 0xbf4ca13ff212e34bf17d90c12e453d08ac7daa4a47d57e85b43f2d4366d43dda#256⟩,
  ⟨.curve .geIsOnCurve           ,   688, 0x7d448719f5f9572bf5402e12d193aff677482d66ff3dcf2748f25c6b7377028c#256⟩,
  ⟨.curve .decompress            , 10495, 0x890056df828a766ee9f65607221e8946fa77c256bb96e231e194d3008cf356f6#256⟩,
  ⟨.curve .scale                 , 73548, 0x126e22125bac80b99b7b7343b4e5e586608216105d4de6f794add34e23b195ca#256⟩,
  ⟨.curve .generate              , 49851, 0x148885ac73813113c523e809bea47ffd8b1daf378d9dd54bf966ccb883b1a984#256⟩,
  ⟨.curve .swu                   , 32780, 0x00f51f4f4bece79003ecad481a125af7176e4de98c3392425cb9146626c13b3b#256⟩,
  ⟨.curve .hashToCurve           , 69844, 0xef4f548b3c6c75175f2ce2d1993b2d199beb16c0a140175c48a1277efc43a99b#256⟩,
  ⟨.curve .linearCombination1    , 85743, 0x3410a9ee333df8c8a01c14115b544327e324e287aa1107e01955bd20506ea987#256⟩,
  ⟨.curve .linearVerify1         , 43579, 0xdc66d331c17f3fdda39946981b39b357d0555c3562ecae02aa2dad163e6c9a2e#256⟩,
  ⟨.curve .pointVerify1          , 41394, 0xbe2a9890f1d5b615147f8241e0609b5cac01ece0a3f9236867b2bfdea1b8044e#256⟩,
  ⟨.curve .bip0340Verify         , 49421, 0x491565fe23a7bdc1842be749509337f96890d5b358b3652090da556654e29549#256⟩,
  ⟨.curve .checkSigVerify        , 50000, 0xb58015546d2852665dd21bf11266267020fa5e275001dd4618fa415625952e68#256⟩]

theorem catalog_length : catalog.length = count := by decide +kernel

def entry (i : Nat) (h : i < count) : Entry := catalog[i]'(by rwa [catalog_length])

/-- No missing or repeated identifiers. -/
theorem entry_id (i : Nat) (h : i < count) : (entry i h).jet.id = i := by
  have all : ∀ k : Fin count, (entry k.val k.isLt).jet.id = k.val := by decide +kernel
  exact all ⟨i, h⟩

/-- The ID also recovers the typed jet in the other direction. -/
theorem entry_jet {A B : Ty} (j : CoreJet A B) :
    let e := entry j.id j.id_lt
    (⟨e.src, e.tgt, e.jet⟩ : Σ A B, CoreJet A B) = ⟨A, B, j⟩ := by
  cases j with
  | scalar op =>
    cases op <;> try rfl
    all_goals
      rename_i v
      cases v <;> rfl
  | window op =>
    cases op
    all_goals
      rename_i s
      cases s <;> rfl
  | shift op v => cases op <;> cases v <;> rfl
  | sha256Ctx8Add size => cases size <;> rfl
  | secp op => cases op <;> rfl
  | curve op => cases op <;> rfl
  | _ => rfl

def cost {A B : Ty} (j : CoreJet A B) : Nat := (entry j.id j.id_lt).cost

def cmr {A B : Ty} (j : CoreJet A B) : Hash256 :=
  Hash256.ofBitVec (entry j.id j.id_lt).root

/-- Merkle-root assignment for `CoreJet`. -/
def jetRoot : Merkle.JetRoot CoreJet where
  cmr j := j.cmr

/-- Static-analysis cost assignment for `CoreJet`. -/
def jetCost : StaticAnalysis.JetCost CoreJet where
  cost j := j.cost

/-! ### Value-level helpers and denotational semantics -/

/-- Interpret a Simplicity 32-bit word (`2^32`) as `BitVec 32`. -/
def toU32 (x : (Ty.word 5).Sem) : BitVec 32 := (Ty.wordEquiv 5).toFun x

/-- Encode a `BitVec 32` as a Simplicity 32-bit word (`2^32`). -/
def ofU32 (x : BitVec 32) : (Ty.word 5).Sem := (Ty.wordEquiv 5).invFun x

/-- Rejection is possible for a failed check or an overflowing byte counter. -/
def eval : {A B : Ty} → CoreJet A B → A.Sem → Option B.Sem
  | _, _, .verify, .inl () => none
  | _, _, .verify, .inr () => some ()
  | _, _, .scalar (w := w) (i := i) op, a =>
      let (c, args) := i.unpack w a
      some (op.eval c args)
  | _, _, .sha256Iv, () => some (ofHash256 SHA256.iv)
  | _, _, .sha256Block, (h, (bl, br)) =>
      some (ofHash256 (SHA256.compress2x32 (toHash256 h) (toHash256 bl) (toHash256 br)))
  | _, _, .window op, a => some (op.eval a)
  | _, _, .shift op v, a => some (op.eval v a)
  | _, _, .secp op, a => some (op.eval a)
  | _, _, .curve op, a => op.eval a
  | _, _, .eq256, (x, y) => some (ofBit (decide (toHash256 x = toHash256 y)))
  | _, _, .sha256Ctx8Init, () => some (ctx8Encode ctx8Init)
  | _, _, .tapdataInit, () => some (ctx8Encode Simplicity.tapdataInit)
  | _, _, .sha256Ctx8Add size, (x, w) =>
      ((ctx8Decode x).bind fun s => ctx8Add s (Ctx8.wordBytes size.ctorIdx w)).map ctx8Encode
  | _, _, .sha256Ctx8AddBuffer511, (x, b) =>
      ((ctx8Decode x).bind fun s => ctx8Add s (Ctx8.bufferBytes 8 b)).map ctx8Encode
  | _, _, .sha256Ctx8Finalize, x => (ctx8Decode x).map fun s => ofHash256 (ctx8Finalize s)

/-- Bundled `JetSem` for `CoreJet` (environment-independent, `Env := Unit`). -/
def jetSem : JetSem CoreJet Unit where
  toJetRoot := jetRoot
  sem j _ a := eval j a

def inBitsTable := catalog.map fun e => e.src.bitSize
def outBitsTable := catalog.map fun e => e.tgt.bitSize
def costTable := catalog.map Entry.cost

theorem entry_arrow {A B : Ty} (j : CoreJet A B) :
    (entry j.id j.id_lt).src = A ∧ (entry j.id j.id_lt).tgt = B := by
  have eq := entry_jet j
  exact ⟨congrArg (·.1) eq, congrArg (·.2.1) eq⟩

theorem inBits_eq {A B : Ty} (j : CoreJet A B) :
    A.bitSize = inBitsTable[j.id]'(by simpa only [inBitsTable, List.length_map, catalog_length] using j.id_lt) := by
  unfold inBitsTable
  rw [List.getElem_map]
  exact congrArg Ty.bitSize (entry_arrow j).1.symm

theorem outBits_eq {A B : Ty} (j : CoreJet A B) :
    B.bitSize = outBitsTable[j.id]'(by simpa only [outBitsTable, List.length_map, catalog_length] using j.id_lt) := by
  unfold outBitsTable
  rw [List.getElem_map]
  exact congrArg Ty.bitSize (entry_arrow j).2.symm

theorem cost_eq {A B : Ty} (j : CoreJet A B) :
    j.cost = costTable[j.id]'(by simpa only [costTable, List.length_map, catalog_length] using j.id_lt) := by
  unfold costTable
  rw [List.getElem_map]
  rfl

/-! ### Pure-kernel sanity checks -/

theorem eval_verify_false : eval .verify (.inl ()) = none := rfl

theorem eval_verify_true : eval .verify (.inr ()) = some () := rfl

theorem eval_add32_carry :
    (eval .add32 (ofU32 0xffffffff#32, ofU32 1#32)).map (fun (c, s) => (toBit c, toU32 s)) =
      some (true, 0#32) := by
  decide +kernel

theorem eval_sha256Block_abc :
    let bl : Hash256 := ⟨0x61626380#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩
    let br : Hash256 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 24#32⟩
    (eval .sha256Block (ofHash256 SHA256.iv, (ofHash256 bl, ofHash256 br))).map toHash256 =
      some ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
            0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ := by
  decide +kernel

end CoreJet

end Simplicity
