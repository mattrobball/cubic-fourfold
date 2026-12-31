module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.hilbert_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.embedded
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.ProjectiveBundle.Proper

public noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open BihomogeneousHilbert
universe u

/-- A proper family of closed subschemes of projective space having fixed Hilbert polynomial and distinguishing all test morphisms over the base makes its parameter scheme projective over the base. -/
theorem projectiveOfFaithfulIdealFamily {V H : Scheme.{u}} (p : H ⟶ V) [IsProper p]
    {n : ℕ} {Q : Polynomial ℚ} (U : (projectiveSpaceOver n H).IdealSheafData)
    (hK : familyOfClosedImmersion U.subschemeι ∈ hilbertFamilies n 1 Q H)
    (faithful : ∀ (T : Scheme.{u}) (a b : T ⟶ H), a ≫ p = b ≫ p →
      U.comap (projectiveSpaceOverMap n a) = U.comap (projectiveSpaceOverMap n b) → a = b) :
    IsProjectiveMorphism p := by
  cases isEmpty_or_nonempty H with
  | inl h =>
    obtain ⟨i⟩ := isInitial_iff_isEmpty.mpr h
    exact ⟨0, i.to _, inferInstance, i.hom_ext _ _⟩
  | inr h =>
    obtain ⟨t⟩ := h
    let K := familyOfClosedImmersion U.subschemeι
    have recover : idealSheafDataOfFamily K hK.1.1 = U := by
      refine Stacks.IdealSheaf.eq_of_pushforwardUnit_iso ?_
      exact pushforwardUnitSubschemeOfFamilyIso K hK.1.1 ≪≫ quotientFamilyOfClosedImmersionIso U.subschemeι
    apply projectiveOfFaithfulHilbertFamily p t le_rfl hK
    intro T a b hab e
    apply faithful T a b hab
    have readBack (L : Subobject (freeModule n 1 (T : Scheme.{u}))) (hL : L ∈ hilbertFamilies n 1 Q T)
        (f : T ⟶ H) (hf : ProjectiveQuot.baseChange f K = L) :
        idealSheafDataOfFamily L hL.1.1 = U.comap (projectiveSpaceOverMap n f) := by
      subst L
      exact (idealSheafDataOfFamily_baseChange f hK.1.1 hL.1.1).trans
        (congrArg (fun J => Scheme.IdealSheafData.comap J (projectiveSpaceOverMap n f)) recover)
    exact (readBack _ (baseChange_mem_hilbertFamilies b hK) a e).symm.trans
      (readBack _ (baseChange_mem_hilbertFamilies b hK) b rfl)

/-- Any proper representative of the bihomogeneous Hilbert functor of a Grothendieck-projective scheme is projective over the base when a tensor power of the product polarization gives a projective embedding. -/
theorem projectiveBihomogeneousHilbert {V W : Scheme.{u}} (w : W ⟶ V)
    [IsGrothendieckProjective w] {n : ℕ} (i : W ⟶ projectiveSpaceOver n V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = w) (M₁ M₂ : InvertibleSheaf W) (d : ℕ)
    (e : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct M₁ M₂) d).obj ≅
      (Scheme.Modules.pullback i).obj (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V))
    (poly : MvPolynomial (Fin 2) ℚ) (H : Over V) [IsProper H.hom]
    (R : (bihomogeneousHilbertSubfunctor W w M₁ M₂ poly).toFunctor.RepresentableBy H) :
    IsProjectiveMorphism H.hom := by
  haveI : IsProper w := IsGrothendieckProjective.isProper w
  let x := R.homEquiv (𝟙 H)
  let J : (pullback H.hom w).IdealSheafData := x.1
  haveI : Flat (J.subschemeι ≫ pullback.fst H.hom w) := x.2.1
  haveI : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst H.hom w) := x.2.2.1
  let U := J.map (graphEmbedding w i hi H.hom)
  have recover : U.comap (graphEmbedding w i hi H.hom) = J := by
    have := isClosedImmersion_graphEmbedding w i hi H.hom
    exact comap_map_of_isClosedImmersion J (graphEmbedding w i hi H.hom)
  have readBack (T : Over V) (a : T ⟶ H) :
      (R.homEquiv a).1 =
        (U.comap (projectiveSpaceOverMap n a.left)).comap (graphEmbedding w i hi T.hom) := by
    have ha := R.homEquiv_comp a (𝟙 H)
    rw [Category.comp_id] at ha
    rw [ha]
    change (baseChangeIdealSheafFunctor w).map a.op J = _
    rw [baseChangeIdealSheafFunctor_map_apply, ← recover]
    have hl : ((Over.pullback w).map a.op.unop).left =
        pullback.lift (pullback.fst T.hom w ≫ a.left) (pullback.snd T.hom w)
          (by rw [Category.assoc, Over.w a, pullback.condition]) :=
      CategoryTheory.Over.pullback_map_left w T
    rw [hl]
    exact comap_graphEmbedding_pullback_map w i hi a U
  apply projectiveOfFaithfulIdealFamily H.hom U
    (map_graphEmbedding_mem_hilbertFamilies w i hi H.hom J M₁ M₂ poly d e x.2)
  intro T a b hab he
  let T' : Over V := Over.mk (a ≫ H.hom)
  let f : T' ⟶ H := Over.homMk a rfl
  let g : T' ⟶ H := Over.homMk b hab.symm
  have hfg : f = g := by
    apply R.homEquiv.injective
    apply Subtype.ext
    rw [readBack T' f, readBack T' g]
    exact congrArg (fun I => Scheme.IdealSheafData.comap I (graphEmbedding w i hi T'.hom)) he
  exact congrArg Over.Hom.left hfg

end HodgeAtoms
