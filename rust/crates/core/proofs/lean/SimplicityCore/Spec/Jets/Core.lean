import SimplicityCore.Spec.Jets.Word
import SimplicityCore.Spec.Digest
import SimplicityCore.Spec.SHA256
import SimplicityCore.Spec.MerkleRoot
import SimplicityCore.Spec.Semantics
import SimplicityCore.Spec.StaticAnalysis

namespace Simplicity

/-- The Core catalog. The scalar constructor carries the width and arrow
of its operation, so invalid combinations cannot be constructed. -/
inductive CoreJet : Ty → Ty → Type where
  | verify : CoreJet (.word 0) .unit
  | scalar {w i B} (op : WordJet w i B) : CoreJet (i.ty w) B
  | sha256Iv : CoreJet .unit (.word 8)
  | sha256Block : CoreJet (.prod (.word 8) (.word 9)) (.word 8)

namespace CoreJet

abbrev add32 := scalar (.add .w32)
abbrev fullAdd32 := scalar (.fullAdd .w32)
abbrev eq32 := scalar (.eq .w32)
abbrev and32 := scalar (.and .w32)
abbrev or32 := scalar (.or .w32)
abbrev xor32 := scalar (.xor .w32)
abbrev ch32 := scalar (.ch .w32)
abbrev maj32 := scalar (.maj .w32)

def count : Nat := 157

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

@[simp] def id : {A B : Ty} → CoreJet A B → Nat
  | _, _, .verify => 0
  | _, _, .scalar op => scalarId op
  | _, _, .sha256Iv => 9
  | _, _, .sha256Block => 10

theorem scalarId_bounds {w i B} (op : WordJet w i B) :
    0 < scalarId op ∧ scalarId op < count := by
  cases op <;> first | decide | (cases w <;> decide) | (rename_i v; cases v <;> decide)

theorem id_lt {A B : Ty} (j : CoreJet A B) : j.id < count := by
  cases j <;> first | decide | exact (scalarId_bounds _).2

/-- Indexed consensus data from `rust-simplicity/src/jet/init/core.rs`.
The arrow is inferred from the jet, never duplicated in the table. -/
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
  ⟨.scalar (.some .w64)     ,  62, 0x1dc245ac6f5b422bd1886ef5144c4dc72c9673155966076cd839681d9ec7f8f5#256⟩]

def entry (i : Nat) (h : i < count) : Entry := catalog[i]'h

/-- No missing or repeated identifiers. -/
theorem entry_id (i : Nat) (h : i < count) : (entry i h).jet.id = i := by
  have all : ∀ k : Fin count, (entry k.val k.isLt).jet.id = k.val := by decide +kernel
  exact all ⟨i, h⟩

/-- The ID also recovers the typed jet in the other direction. -/
theorem entry_jet {A B : Ty} (j : CoreJet A B) :
    let e := entry j.id j.id_lt
    (⟨e.src, e.tgt, e.jet⟩ : Σ A B, CoreJet A B) = ⟨A, B, j⟩ := by
  cases j with
  | scalar op => cases op <;> first | rfl | (rename_i v; cases v <;> rfl)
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

/-- Interpret a Simplicity 256-bit word (`2^256`) as a `Hash256`. -/
def toHash256 (x : (Ty.word 8).Sem) : Hash256 := Hash256.ofBitVec ((Ty.wordEquiv 8).toFun x)

/-- Encode a `Hash256` as a Simplicity 256-bit word (`2^256`). -/
def ofHash256 (h : Hash256) : (Ty.word 8).Sem := (Ty.wordEquiv 8).invFun h.toBitVec

/-- Only `verify` can reject its input. -/
def eval : {A B : Ty} → CoreJet A B → A.Sem → Option B.Sem
  | _, _, .verify, .inl () => none
  | _, _, .verify, .inr () => some ()
  | _, _, .scalar (w := w) (i := i) op, a =>
      let (c, args) := i.unpack w a
      some (op.eval c args)
  | _, _, .sha256Iv, () => some (ofHash256 SHA256.iv)
  | _, _, .sha256Block, (h, (bl, br)) =>
      some (ofHash256 (SHA256.compress2x32 (toHash256 h) (toHash256 bl) (toHash256 br)))

/-- Bundled `JetSem` for `CoreJet` (environment-independent, `Env := Unit`). -/
def jetSem : JetSem CoreJet Unit where
  toJetRoot := jetRoot
  sem j _ a := eval j a

def inBitsTable := catalog.map fun e => e.src.bitSize
def outBitsTable := catalog.map fun e => e.tgt.bitSize
def costTable := catalog.map Entry.cost

theorem entry_arrow {A B : Ty} (j : CoreJet A B) :
    (entry j.id j.id_lt).src = A ∧ (entry j.id j.id_lt).tgt = B := by
  exact ⟨congrArg (fun p => p.1) (entry_jet j), congrArg (fun p => p.2.1) (entry_jet j)⟩

theorem inBits_eq {A B : Ty} (j : CoreJet A B) :
    A.bitSize = inBitsTable[j.id]'(by rw [inBitsTable, List.length_map]; exact j.id_lt) := by
  unfold inBitsTable; rw [List.getElem_map]
  exact congrArg Ty.bitSize (entry_arrow j).1.symm

theorem outBits_eq {A B : Ty} (j : CoreJet A B) :
    B.bitSize = outBitsTable[j.id]'(by rw [outBitsTable, List.length_map]; exact j.id_lt) := by
  unfold outBitsTable; rw [List.getElem_map]
  exact congrArg Ty.bitSize (entry_arrow j).2.symm

theorem cost_eq {A B : Ty} (j : CoreJet A B) :
    j.cost = costTable[j.id]'(by rw [costTable, List.length_map]; exact j.id_lt) := by
  unfold costTable; rw [List.getElem_map]; rfl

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
