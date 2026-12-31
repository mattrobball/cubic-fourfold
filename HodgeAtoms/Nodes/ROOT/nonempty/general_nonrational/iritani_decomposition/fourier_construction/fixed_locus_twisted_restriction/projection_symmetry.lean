module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_symmetry
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A pointed symmetry on each glued family transports to the pullback
of the stack projection, including for labels defined only after pullback. -/
theorem bigJFixed_projection_symmetry (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : FppfSliceStack S) :
    let P := degreeStableMapProperty Y n β
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (α : X.val ⟶ P.fullsubcategory)
      (H : X.val.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
      (e : Pseudofunctor.CoGrothendieck.map α ≅ H)
      (hb : ∀ x, (H.obj x).base = x.base)
      (_ : ∀ x, (e.hom.app x).base = eqToHom (hb x).symm),
    (∀ x (g : (H.obj x).base ⟶ T.X),
      let G := (H.obj x).fiber.obj.of.obj
      ∃ σ : G.curve ≅ G.curve, σ.hom.hom ≫ G.map =
        G.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act (H.obj x).base g).hom) →
    ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (W : Over S) (π : W ⟶ U) (g : W ⟶ T.X),
      let G := (markedMapPull Y.over.hom n π).obj (((α.app ⟨op U⟩).toFunctor.obj x).obj)
      ∃ σ : G.of.obj.curve ≅ G.of.obj.curve, σ.hom.hom ≫ G.of.obj.map =
        G.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act W g).hom := by
  intro P α H e hb he sym U x W π g G
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y n β
  let y := Pseudofunctor.CoGrothendieck.domainCartesianLift (F := X.val) x π
  let L := Pseudofunctor.CoGrothendieck.map α
  let z : X.val.CoGrothendieck := ⟨U,x⟩
  let f : H.obj y ⟶ L.obj z := e.inv.app y ≫ L.map
    (Pseudofunctor.CoGrothendieck.cartesianLift (F := X.val) x π)
  have hi : (e.inv.app y).base = eqToHom (hb y) := by
    have eq : (e.inv.app y).base ≫ (e.hom.app y).base = 𝟙 _ :=
      congrArg (fun a : H.obj y ⟶ H.obj y => a.base) (e.inv_hom_id_app y)
    rw [he] at eq
    apply (cancel_mono (eqToHom (hb y).symm)).mp
    exact eq.trans (eqToHom_comp_symm_self _).symm
  have hf : f.base = eqToHom (hb y) ≫ π := by
    change (e.inv.app y).base ≫ π = _
    rw [hi]
  suffices ∀ (B : P.fullsubcategory.CoGrothendieck) (hB : B.base = W)
      (a : B ⟶ L.obj z) (_ : a.base = eqToHom hB ≫ π),
      (∀ l : B.base ⟶ T.X, ∃ σ : B.fiber.obj.of.obj.curve ≅ B.fiber.obj.of.obj.curve,
        σ.hom.hom ≫ B.fiber.obj.of.obj.map = B.fiber.obj.of.obj.map ≫
          ((TargetPresheafAction.ofModObj T Y.over).act B.base l).hom) →
      ∃ σ : G.of.obj.curve ≅ G.of.obj.curve, σ.hom.hom ≫ G.of.obj.map =
        G.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act W g).hom from
    this (H.obj y) (hb y) f hf (sym y)
  rintro ⟨B,b⟩ hB a ha s
  change B = W at hB
  subst B
  obtain ⟨σ,hs⟩ := s g
  have ar : Nonempty (b.obj ⟶ G) := by
    have h : a.base = π := ha.trans (Category.id_comp _)
    have ap := a.fiber
    rw [h] at ap
    exact ⟨ap.hom⟩
  obtain ⟨l⟩ := ar
  let k := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso l.iso
  refine ⟨k.symm ≪≫ σ ≪≫ k,?_⟩
  have h₁ : k.hom.hom ≫ G.of.obj.map = b.obj.of.obj.map := l.iso.hom.hom.hom_comp_map
  have h₂ : k.inv.hom ≫ b.obj.of.obj.map = G.of.obj.map := l.iso.inv.hom.hom_comp_map
  change σ.hom.hom ≫ b.obj.of.obj.map = b.obj.of.obj.map ≫ _ at hs
  simp only [Iso.trans_hom,Iso.symm_hom,PointedPrestableFamily.comp_hom,Category.assoc,h₁,hs]
  rw [← Category.assoc,h₂]
end HodgeAtoms
