import Scholz

namespace Scholz

theorem Hansen.anchor_mem (h : Hansen m t xs) : m∈t::xs := by
  induction h with
  | one => simp
  | mark => simp
  | add _ _ _ ih => exact List.mem_cons_of_mem _ ih

end Scholz
