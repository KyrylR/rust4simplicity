# Strip Lean line (`--`) and nested block (`/- ... -/`) comments and print `FILE:LINE` with the remaining code.
# Pass `-v strip_strings=1` to drop regular (`"..."`) and raw (`r#"..."#`) string literals as well.
FNR == 1 {
    depth = 0
    instr = 0
    raw = -1
}
{
    out = ""
    i = 1
    n = length($0)
    keep = !strip_strings
    while (i <= n) {
        c = substr($0, i, 1)
        d = substr($0, i, 2)
        if (depth > 0) {
            if (d == "/-") {
                depth++
                i += 2
            } else if (d == "-/") {
                depth--
                i += 2
            } else {
                i++
            }
        } else if (raw >= 0) {
            if (keep) out = out c
            if (c == "\"") {
                hashes = 0
                while (i + 1 + hashes <= n && substr($0, i + 1 + hashes, 1) == "#") {
                    hashes++
                }
                if (hashes >= raw) {
                    if (keep) out = out substr($0, i + 1, raw)
                    i += 1 + raw
                    raw = -1
                } else {
                    i++
                }
            } else {
                i++
            }
        } else if (instr) {
            if (keep) out = out c
            if (c == "\\") {
                if (keep) out = out substr($0, i + 1, 1)
                i += 2
            } else {
                if (c == "\"") instr = 0
                i++
            }
        } else if (d == "/-") {
            depth = 1
            i += 2
        } else if (d == "--") {
            break
        } else if (c == "r" && (i == 1 || substr($0, i - 1, 1) !~ /[A-Za-z0-9_]/)) {
            j = i + 1
            while (j <= n && substr($0, j, 1) == "#") {
                j++
            }
            if (j <= n && substr($0, j, 1) == "\"") {
                raw = j - i - 1
                if (keep) out = out substr($0, i, j - i + 1)
                i = j + 1
            } else {
                out = out c
                i++
            }
        } else {
            if (c == "\"") {
                instr = 1
                if (keep) out = out c
            } else {
                out = out c
            }
            i++
        }
    }
    print FILENAME ":" FNR ": " out
}
