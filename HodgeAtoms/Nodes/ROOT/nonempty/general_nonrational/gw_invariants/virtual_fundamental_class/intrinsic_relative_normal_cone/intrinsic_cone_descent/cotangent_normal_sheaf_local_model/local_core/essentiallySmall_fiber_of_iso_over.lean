module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_fibres_small
public import Mathlib.CategoryTheory.FiberedCategory.Fibered

public section

open CategoryTheory

namespace HodgeAtoms.Stack.CotangentLocal

universe w

/-- A fully faithful comparison of total categories over a faithful change of tests
reflects essential smallness of fibres even when the square commutes up to isomorphism. -/
theorem essentiallySmall_fiber_of_iso_over {E E' D D' : Type*}
    [Category* E] [Category* E'] [Category* D] [Category* D']
    (M : E ⥤ E') (p : E ⥤ D) (q : E' ⥤ D') (T : D ⥤ D')
    [M.Full] [M.Faithful] [T.Faithful] [q.IsFibered]
    (e : M ⋙ q ≅ p ⋙ T) (U : D) [EssentiallySmall.{w} (q.Fiber (T.obj U))] :
    EssentiallySmall.{w} (p.Fiber U) := by
  have lift (x : E) : ∃ (y : E') (h : q.obj y = T.obj (p.obj x)) (i : y ≅ M.obj x),
      q.map i.hom = eqToHom h ≫ e.inv.app x := by
    obtain ⟨y, f, hf⟩ := IsPreFibered.exists_isCartesian q
      (a := M.obj x) rfl (e.inv.app x)
    have := Functor.IsStronglyCartesian.isIso_of_base_isIso q (e.inv.app x) f
    refine ⟨y, IsHomLift.domain_eq q (e.inv.app x) f, asIso f, ?_⟩
    simpa using IsHomLift.fac' q (e.inv.app x) f
  choose Y h i hi using lift
  let N := M.copyObj Y (fun x => (i x).symm)
  let a : N ≅ M := (M.isoCopyObj Y (fun x => (i x).symm)).symm
  have : N.Full := Functor.Full.of_iso a.symm
  have : N.Faithful := Functor.Faithful.of_iso a.symm
  have hn : N ⋙ q = p ⋙ T := by
    refine Functor.ext_of_iso (Functor.isoWhiskerRight a q ≪≫ e) h ?_
    intro x
    change q.map (i x).hom ≫ e.hom.app x = _
    simp [hi]
    rfl
  have := essentiallySmall_fiber_of_fully_faithful N (p ⋙ T) q hn (T.obj U)
  let I : p.Fiber U ⥤ E := Functor.Fiber.fiberInclusion
  have hI : I ⋙ (p ⋙ T) = (Functor.const (p.Fiber U)).obj (T.obj U) := by
    rw [← Functor.assoc, show I ⋙ p = _ from Functor.Fiber.fiberInclusion_comp_eq_const]
    exact Functor.ext (fun _ => rfl) (by intros; simp)
  let L := Functor.Fiber.inducedFunctor hI
  have : L.Faithful := by
    have : (L ⋙ Functor.Fiber.fiberInclusion).Faithful := by
      change (Functor.Fiber.fiberInclusion (p := p) (S := U)).Faithful
      infer_instance
    exact Functor.Faithful.of_comp L Functor.Fiber.fiberInclusion
  have : L.Full := by
    refine ⟨fun {x y} f => ?_⟩
    let g : x.val ⟶ y.val := f.val
    have hg : (p ⋙ T).IsHomLift (𝟙 (T.obj U)) g := f.property
    have hv : p.IsHomLift (𝟙 U) g := by
      apply IsHomLift.of_fac' p (𝟙 U) g x.property y.property
      apply T.map_injective
      simpa [eqToHom_map] using IsHomLift.fac' (p ⋙ T) (𝟙 (T.obj U)) g
    exact ⟨⟨g, hv⟩, Functor.Fiber.hom_ext rfl⟩
  exact essentiallySmall_of_fully_faithful L

end HodgeAtoms.Stack.CotangentLocal
