module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

set_option quotPrecheck false
local notation "P(" W "," x ")" => stableMapPointedFamily ((CoGrothendieck.map
  (StableMapMarkedCotangentPresentation.π W)).obj x)

/-- The normalized cross ratio evaluated at the universal point is a
natural function on an open containing the first marked section. -/
theorem exists_stackCrossFunction {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM)
    {i j k : Fin n} (hij : j ≠ i) (hk : k ≠ i) :
    ∃ A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
        (U := W.U.toSchPseudofunctor) W.π,
    let O := fun x : CoGrothendieck W.U.toSchPseudofunctor =>
      (A.point x).1 ⁻¹ᵁ crossDomain P(W,x) i j
    let w := fun (x : CoGrothendieck W.U.toSchPseudofunctor) (h : O x = ⊤) =>
      ((A.point x).1.appLE (crossDomain P(W,x) i j) ⊤ h.ge).hom
        (crossFunction P(W,x) (stableMapPointedFamily_genusZero _) hij hk)
    (∀ (T : Scheme.{0}) (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩),
      O (CoGrothendieck.mk T (((W.σ i).app ⟨op T⟩).toFunctor.obj m)) = ⊤) ∧
    (∀ (x y : CoGrothendieck W.U.toSchPseudofunctor) (f : x ⟶ y),
      O x = f.base ⁻¹ᵁ O y ∧ ∀ hx hy, w x hx = f.base.appTop (w y hy)) ∧
    (∀ (T : Scheme.{0}) (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ (W.π.app ⟨op T⟩).toFunctor.obj (((W.σ i).app ⟨op T⟩).toFunctor.obj m)),
      (stableMapCurveMark i (CoGrothendieck.mk T m)).1 ≫
        (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) =
      (A.point (CoGrothendieck.mk T (((W.σ i).app ⟨op T⟩).toFunctor.obj m))).1) := by
  obtain ⟨A,marks,_⟩ := exists_presentation_sections W
  refine ⟨A, ?_, ?_, fun T m => marks T m i⟩
  · intro T m
    obtain ⟨c⟩ := W.section_comp_proj_iso i
    let θ : m ≅ (W.π.app ⟨op T⟩).toFunctor.obj (((W.σ i).app ⟨op T⟩).toFunctor.obj m) :=
      { hom := (c.inv.as.app ⟨op T⟩).toNatTrans.app m
        inv := (c.hom.as.app ⟨op T⟩).toNatTrans.app m
        hom_inv_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app m) c.inv_hom_id
        inv_hom_id := congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app m) c.hom_inv_id }
    let z := (CoGrothendieck.map W.π).obj
      (CoGrothendieck.mk T (((W.σ i).app ⟨op T⟩).toFunctor.obj m))
    have he := (marks T m i θ).symm.trans
      (stableMapCurveMark_natural i ((CoGrothendieck.ι _ T).map θ.hom))
    apply top_unique
    intro t _
    dsimp only
    rw [he]
    exact marking_mem_crossDomain (stableMapPointedFamily z)
      (stableMapPointedFamily_genusZero z) hij t
  · intro x y f
    let u := (CoGrothendieck.map W.π).map f
    have sq := stableMapCurve_isPullback u
    have hm := fun b => stableMapCurveMark_natural b u
    have h := crossDomain_baseChange (P' := P(W,x)) (P := P(W,y)) sq hm
      (stableMapPointedFamily_genusZero _) (stableMapPointedFamily_genusZero _) hij
    have hw := crossFunction_baseChange (P' := P(W,x)) (P := P(W,y)) sq hm
      (stableMapPointedFamily_genusZero _) (stableMapPointedFamily_genusZero _) hij hk h.le
    dsimp only
    constructor
    · rw [h, ← Scheme.Hom.comp_preimage, A.point_comp f, Scheme.Hom.comp_preimage]
    · intro hx hy
      rw [hw]
      change _ = (f.base.app (⊤ : y.base.Opens)).hom _
      rw [Scheme.Hom.app_eq_appLE]
      exact (appLE_appLE_apply _ _ _ _ _).trans
        ((appLE_apply_congr (A.point_comp f) _ _ _).trans (appLE_appLE_apply _ _ _ _ _).symm)
end HodgeAtoms
