module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transport a natural family of dual-to-conormal morphisms from other
terminal presentations of the same base changes to the given ones, preserving
epimorphisms and the transport formula. -/
theorem descend_terminal_conormal_comparisons_hom_epi
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (N : StackFiniteLocallyFreeModule F) :
    let I := {A : ClosedBaseChangeChart i // IsRepresentableWith (HoldsViaSome @Etale) A.t}
    ∀ (y : I → F.toSchPseudofunctor.CoGrothendieck)
      (j : ∀ A : I, (y A).base ⟶ A.val.T)
      [_hj : ∀ A, AlgebraicGeometry.IsClosedImmersion (j A)]
      (δ : ∀ A : I, (Pseudofunctor.CoGrothendieck.map i).obj (y A) ⟶ schemePointObject A.val.t)
      (_ : ∀ A, (δ A).base = j A)
      (_ : ∀ A, Nonempty (IsTerminal (CostructuredArrow.mk (δ A))))
      (q : ∀ A, (N.pullback (y A)).dual.obj ⟶ (j A).conormal.obj)
      (_ : ∀ A, Epi (q A)),
    (∀ (B A : I) (f : y B ⟶ y A) (b : schemePointObject B.val.t ⟶ schemePointObject A.val.t),
      (Pseudofunctor.CoGrothendieck.map i).map f ≫ δ A = δ B ≫ b →
      ∀ sq : IsPullback (j B) f.base b.base (j A),
        (Scheme.Modules.pullback f.base).map (q A) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso f.base _ _ (stackFiniteLocallyFree_trans N f)).hom ≫ (q B)) →
    ∃ Q : ∀ A : I, (N.pullback A.val.u).dual.obj ⟶ A.val.immersion.conormal.obj,
      (∀ (B A : I) (a : B.val.u ⟶ A.val.u) (b : schemePointObject B.val.t ⟶ schemePointObject A.val.t),
        (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.val.arrow = B.val.arrow ≫ b →
        ∀ sq : IsPullback B.val.immersion a.base b.base A.val.immersion,
          (Scheme.Modules.pullback a.base).map (Q A) ≫ conormalCartesianMap sq =
            (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫ (Q B)) ∧
      (∀ A, Epi (Q A)) ∧
      ∀ (A : I) (mA : A.val.u ⟶ y A),
        (Pseudofunctor.CoGrothendieck.map i).map mA ≫ δ A = A.val.arrow →
        ∀ (pull : IsPullback A.val.immersion mA.base (𝟙 A.val.T) (j A)),
          Q A = (dualPullbackIsoOfIso mA.base _ _ (stackFiniteLocallyFree_trans N mA)).inv ≫
            (Scheme.Modules.pullback mA.base).map (q A) ≫ conormalCartesianMap pull := by
  intro I y j hj δ hbase ht q hqepi hn
  let L := Pseudofunctor.CoGrothendieck.map i
  have factor : ∀ A : I, ∃ m : A.val.u ⟶ y A, L.map m ≫ δ A = A.val.arrow :=
    fun A => ((terminal_arrow_iff (δ A)).mp (ht A) _ A.val.arrow).exists
  choose m0 hm0 using factor
  have pull : ∀ A : I, IsPullback A.val.immersion (m0 A).base (𝟙 A.val.T) (j A) := by
    intro A
    rw [← hbase]
    exact (isPullback_of_terminal_arrows (δ A) (ht A) A.val.arrow A.val.cartesian
      (𝟙 _) (m0 A) ((Category.comp_id _).trans (hm0 A).symm)).flip
  let Q : ∀ A : I, (N.pullback A.val.u).dual.obj ⟶ A.val.immersion.conormal.obj := fun A =>
    (dualPullbackIsoOfIso (m0 A).base _ _ (stackFiniteLocallyFree_trans N (m0 A))).inv ≫
      (Scheme.Modules.pullback (m0 A).base).map (q A) ≫ conormalCartesianMap (pull A)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro B A a b h sq
    obtain ⟨f, hf, -⟩ := (terminal_arrow_iff (δ A)).mp (ht A) _ (δ B ≫ b)
    have eq : a ≫ m0 A = m0 B ≫ f := by
      apply ((terminal_arrow_iff (δ A)).mp (ht A) _ (B.val.arrow ≫ b)).unique
      · rw [CategoryTheory.Functor.map_comp, Category.assoc, hm0, h]
      · rw [CategoryTheory.Functor.map_comp, Category.assoc, hf, ← Category.assoc, hm0]
    have sf : IsPullback (j B) f.base b.base (j A) := by
      rw [← hbase, ← hbase]
      exact (isPullback_of_terminal_arrows (δ A) (ht A) (δ B) (ht B) b f hf.symm).flip
    have both : IsPullback B.val.immersion (a ≫ m0 A).base b.base (j A) := by
      rw [← hbase]
      have comm : B.val.arrow ≫ b = L.map (a ≫ m0 A) ≫ δ A := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc, hm0, h]
      exact (isPullback_of_terminal_arrows (δ A) (ht A) B.val.arrow B.val.cartesian b _ comm).flip
    have hq : (q B) =
        (dualPullbackIsoOfIso f.base _ _ (stackFiniteLocallyFree_trans N f)).inv ≫
          (Scheme.Modules.pullback f.base).map (q A) ≫ conormalCartesianMap sf :=
      (Iso.eq_inv_comp _).2 (hn B A f b hf sf).symm
    apply (Iso.inv_comp_eq _).mp
    refine (dual_to_conormal_pullback_comp N a (m0 A) (pull A) sq (a ≫ m0 A)
      rfl (Category.comp_id _).symm both (q A)).trans ?_
    refine (dual_to_conormal_pullback_comp N (m0 B) f sf (pull B) (a ≫ m0 A)
      eq (Category.id_comp _).symm both (q A)).symm.trans ?_
    rw [← hq]
  · intro A
    haveI := hqepi A
    haveI : AlgebraicGeometry.IsClosedImmersion (j A) := hj A
    have h1 : Epi ((Scheme.Modules.pullback (m0 A).base).map (q A)) :=
      schemeModulesPullback_map_epi (m0 A).base (q A)
    have h2 : IsIso (conormalCartesianMap (pull A)) :=
      conormalCartesianMap_isIso_of_flat (pull A)
    haveI := h1
    haveI := h2
    exact epi_comp _ _
  · intro A mA hmA pullA
    have hmm : mA = m0 A :=
      ((terminal_arrow_iff (δ A)).mp (ht A) _ A.val.arrow).unique hmA (hm0 A)
    subst hmm
    rfl

end HodgeAtoms.Stack
