import SungmaCheck.Cases
import SungmaCheck.Finite

/-!
# The document's rules are finite
-/

namespace SungmaCheck.Cases

/-- The document's rules, with any finite facts. -/
def docListing (F : Facts) : (doc F).Listing where
  facts := F
  mem_facts _ _ h := h
  relations := ["member", "viewer", "owner", "banned", "parent"]
  mem_relations n e h := by
    change rules n = some e at h
    unfold rules at h
    split at h <;> simp_all

end SungmaCheck.Cases
