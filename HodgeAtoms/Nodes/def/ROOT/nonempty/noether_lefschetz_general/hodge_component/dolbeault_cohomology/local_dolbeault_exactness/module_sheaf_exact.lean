module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

/-- A short complex of sheaves of modules on a topological space is exact as soon as every
section killed by the second map has, near each point of its open, a preimage under the first
map. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.module_sheaf_exact"]
theorem HodgeAtoms.moduleSheafExactOfLocalLift {X : TopCat.{u}} {R : Type u} [Ring R]
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X))
    (hlocal : ∀ (x : X) (U : Opens X) (_ : x ∈ U) (s : S.X₂.obj.obj (op U)),
      S.g.hom.app (op U) s = 0 →
        ∃ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U) (t : S.X₁.obj.obj (op V)),
          S.f.hom.app (op V) t = S.X₂.obj.map i.op s) :
    S.Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  let A : TopCat.Presheaf (ModuleCat.{u} R) X := S.X₁.obj
  let B : TopCat.Presheaf (ModuleCat.{u} R) X := S.X₂.obj
  let C : TopCat.Presheaf (ModuleCat.{u} R) X := S.X₃.obj
  let f : A ⟶ B := S.f.hom
  let g : B ⟶ C := S.g.hom
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq B z
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map g (B.germ U x hxU s) = 0 at hz
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
  have hz' : C.germ U x hxU (g.app (op U) s) = C.germ U x hxU 0 := by
    rw [map_zero]
    exact hz
  obtain ⟨W, hxW, iWU, iWU', hW⟩ := C.germ_eq x hxU hxU (g.app (op U) s) 0 hz'
  have hWs : g.app (op W) (B.map iWU.op s) = 0 := by
    rw [← ConcreteCategory.comp_apply, g.naturality, ConcreteCategory.comp_apply]
    simpa using hW
  obtain ⟨V, hxV, iVW, t, ht⟩ := hlocal x W hxW (B.map iWU.op s) hWs
  refine ⟨A.germ V x hxV t, ?_⟩
  change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map f (A.germ V x hxV t) =
    B.germ U x hxU s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change B.germ V x hxV (f.app (op V) t) = _
  have ht' : f.app (op V) t = B.map iVW.op (B.map iWU.op s) := ht
  rw [ht', B.germ_res_apply iVW x hxV, B.germ_res_apply iWU x hxW]

end
