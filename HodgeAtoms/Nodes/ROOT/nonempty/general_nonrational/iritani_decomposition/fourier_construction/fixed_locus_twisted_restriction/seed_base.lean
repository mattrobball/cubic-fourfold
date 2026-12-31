module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.classifying_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_bases
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Bicategory

seal stableMapDMRealization in
/-- The comparison of the central families lifts to an equivalence of the chosen
prestable bases, compatible with the two classifying maps. -/
theorem bigJFixed_seed_base {Q : StackOver (Spec (.of ℂ))}
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {Δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x₁ : StackOver.Hom Q M(Y,k,Δ)) (x₂ : StackOver.Hom Q M(F,m,β))
  (T₁ : PrestableTheory Y k Δ) (T₂ : PrestableTheory F m β)
  (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
  (ρ : Fin k ≃ Fin m) :
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    ∀ u : L ⋙ stableMapCurve Y k Δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) →
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k Δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) →
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    ∃ w : StackOver.Hom T₂.base T₁.base, StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := T₂.B) (Y := T₁.B) w.left ∧
      Nonempty (Cell(Q.X,T₁.B;x₁.left.vcomp T₁.p,(x₂.left.vcomp T₂.p).vcomp w.left)) := by
  have h : k = m := Fin.equiv_iff_eq.mp ⟨ρ⟩
  subst m
  intro L R u hb _ht hm
  obtain ⟨a,_,ab,_,ha,_,⟨ar⟩,_⟩ :=
    bigJFixed_nocut_bases μ₂.toCurveStackModel μ₁.toCurveStackModel ρ
  let w : StackOver.Hom T₂.base T₁.base := Over.homMk a
    (hom_schemeStack_eq_of_iso (X := T₂.B) ar)
  refine ⟨w,ha,?_⟩
  obtain ⟨e,_⟩ := bigJFixed_classifying_cell
    (x₁.left.vcomp (T₁.p.vcomp μ₁.b)) (x₂.left.vcomp (T₂.p.vcomp μ₂.b)) ρ
    (L ⋙ stableMapCurve Y k Δ) (R ⋙ stableMapCurve F k β)
    (fun z => stableMapCurveBase (L.obj z)) (fun z => stableMapCurveBase (R.obj z))
    (fun z j => (stableMapCurveMark j (L.obj z)).1)
    (fun z j => (stableMapCurveMark j (R.obj z)).1)
    (fun z => μ₁.total (L.obj z)) (fun z => μ₂.total (R.obj z))
    (fun z => μ₁.total_base (L.obj z)) (fun z => μ₂.total_base (R.obj z))
    (fun z => μ₁.total_mark (L.obj z)) (fun z => μ₂.total_mark (R.obj z))
    (fun {z t} f => (markedCurveTotalMap_map_comp x₁.left (T₁.p.vcomp μ₁.b) f _).trans
      (μ₁.total_map (L.map f)))
    (fun {z t} f => (markedCurveTotalMap_map_comp x₂.left (T₂.p.vcomp μ₂.b) f _).trans
      (μ₂.total_map (R.map f))) u hb hm
  obtain ⟨p⟩ := T₁.theory.valid.2.2.1
  obtain ⟨r⟩ := T₂.theory.valid.2.2.1
  have hs : Nonempty (Cell(Q.X,schemeStack (Spec (.of ℂ));
    (x₁.left.vcomp T₁.p).vcomp T₁.theory.b,
    ((x₂.left.vcomp T₂.p).vcomp a).vcomp T₁.theory.b)) := by
    refine ⟨?_⟩
    exact associator (B := SchPseudofunctor.{0}) x₁.left T₁.p T₁.theory.b ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) x₁.left p ≪≫
      eqToIso ((Over.w x₁).trans (Over.w x₂).symm) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) x₂.left r.symm ≪≫
      (associator (B := SchPseudofunctor.{0}) x₂.left T₂.p T₂.theory.b).symm ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) (x₂.left.vcomp T₂.p) ar.symm ≪≫
      (associator (B := SchPseudofunctor.{0}) (x₂.left.vcomp T₂.p) a T₁.theory.b).symm
  obtain ⟨c,_⟩ := bigJFixed_nocut_lift μ₁.b T₁.theory.b μ₁.base_equiv
    x₁.left T₁.p (x₂.left.vcomp T₂.p) a μ₂.b (markedCurveStackReindex k ρ) ab
    (e ≪≫ whiskerRightIso (B := SchPseudofunctor.{0})
      (associator (B := SchPseudofunctor.{0}) x₂.left T₂.p μ₂.b).symm _) hs
  exact ⟨c⟩

end HodgeAtoms.Stack
