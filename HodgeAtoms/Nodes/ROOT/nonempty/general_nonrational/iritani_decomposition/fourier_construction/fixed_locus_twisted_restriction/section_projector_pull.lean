module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_theta_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projector
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- The spectral summand of sections commutes with pullback along a
comparison cell when the relative theory has the pulled projector.
The two section operators need only dualize to the respective operators. -/
theorem bigJFixed_section_projector_pull {M T W : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hW : IsDeligneMumford W)
    (p : StackInGroupoids.Hom T M) (j : StackInGroupoids.Hom W T)
    (τ : StackInGroupoids.Hom W M) (ep : Cell(W,M;j.vcomp p,τ))
    {E N : D[M]} (Θ : E ≅ complexDual N) :
    let H := dmStackDerivedPullback p hM hT
    let J := dmStackDerivedPullback j hT hW
    let K := dmStackDerivedPullback τ hM hW
    let l := dmEtaleDerivedTriangleComparison p j τ ep hT hM hW
    ∀ {A B : D[T]} (P : Retract A (H.obj E)) (S : Retract B (H.obj N))
      (i : H.obj (complexDual N) ≅ complexDual (H.obj N))
      (u : K.obj (complexDual N) ≅ complexDual (K.obj N)),
    i.hom = dualPullback hM hT p N →
    u.hom = dualPullback hM hW τ N →
    ∀ (a : H.obj E ⟶ H.obj E) (b : H.obj N ⟶ H.obj N)
      (σ : SheafOfModules.unit (ringCatSheaf Ret[T]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[T])),
    a ≫ (H.mapIso Θ ≪≫ i).hom = (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap b →
    bigJFixed_spectral_retract (a - derivedUnitAction (Z := T) σ _) P →
    bigJFixed_spectral_retract (b - derivedUnitAction (Z := T) σ _) S →
    ∀ (c : K.obj E ⟶ K.obj E) (d : K.obj N ⟶ K.obj N)
      (ω : SheafOfModules.unit (ringCatSheaf Ret[W]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[W])),
    (∃ Z : (etaleLocallyPerfect W.toSchPseudofunctor).FullSubcategory,
      Nonempty (K.obj N ≅ (etaleDerivedModuleEquivalence W hW).functor.obj Z.obj.obj)) →
    c ≫ (K.mapIso Θ ≪≫ u).hom = (K.mapIso Θ ≪≫ u).hom ≫ complexDualMap d →
    bigJFixed_spectral_retract (c - derivedUnitAction (Z := W) ω _)
      ((P.map J).trans (l.app E).retract) →
    bigJFixed_spectral_retract (d - derivedUnitAction (Z := W) ω _)
      ((S.map J).trans (l.app N).retract) := by
  intro H J K l A B P S i u hi hu a b σ ha hp hs c d ω perf hc hq
  let I := H.mapIso Θ ≪≫ i
  let U := K.mapIso Θ ≪≫ u
  obtain ⟨R,ri,rr,hR⟩ := bigJFixed_spectral_pair σ b a I ha S hs
  have er : R.r ≫ R.i = P.r ≫ P.i := by
    obtain ⟨m,n,v⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
    obtain ⟨m',n',v'⟩ := (bigJFixed_spectral_retract_iff ..).mp hR
    simpa only [Category.id_comp,Category.comp_id] using
      bigJFixed_projector_compatibility P R _ _ m n m' n' v v' (𝟙 (H.obj E)) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have e : (P.r ≫ P.i) ≫ I.hom = I.hom ≫ complexDualMap (S.r ≫ S.i) := by
    rw [← er,rr,ri,complexDualMap_comp]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [I,Iso.trans_hom,Functor.mapIso_hom,hi,Category.assoc] at e
  have e' := bigJFixed_arm_theta_point hM hT hW p p j τ ep ep Θ.hom
    (P.r ≫ P.i) (S.r ≫ S.i) (by simpa only [Category.assoc] using e)
  let Q := (P.map J).trans (l.app E).retract
  let V := (S.map J).trans (l.app N).retract
  have eq : (Q.r ≫ Q.i) ≫ U.hom = U.hom ≫ complexDualMap (V.r ≫ V.i) := by
    change ((l.inv.app E ≫ J.map P.r) ≫ (J.map P.i ≫ l.hom.app E)) ≫ U.hom =
      U.hom ≫ complexDualMap ((l.inv.app N ≫ J.map S.r) ≫ (J.map S.i ≫ l.hom.app N))
    simpa only [U,Iso.trans_hom,Functor.mapIso_hom,hu,J,K,l,Functor.map_comp,Category.assoc] using e'
  obtain ⟨S',L,hS',li,lr,el⟩ := bigJFixed_arm_section_projector hW perf U Q c d ω hq hc
  have ed : complexDualMap (S'.r ≫ S'.i) = complexDualMap (V.r ≫ V.i) := by
    apply (cancel_epi U.hom).mp
    rw [← eq,← el,li,lr,complexDualMap_comp]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply bigJFixed_spectral_projector hS'
  let := derivedSheafMonoidalClosedData Ret[W]
  obtain ⟨Z,⟨f⟩⟩ := perf
  have : IsIso (TauCeti.doubleDualMap ((etaleDerivedModuleEquivalence W hW).functor.obj Z.obj.obj)) :=
    etalePerfectBidual W hW Z
  have : IsIso (TauCeti.doubleDualMap (K.obj N)) := TauCeti.isIso_doubleDualMap_of_iso f.symm
  apply (cancel_mono (TauCeti.doubleDualMap (K.obj N))).mp
  exact (TauCeti.doubleDualMap_naturality (S'.r ≫ S'.i)).trans
    ((congrArg (fun m => TauCeti.doubleDualMap (K.obj N) ≫ complexDualMap m) ed).trans
      (TauCeti.doubleDualMap_naturality (V.r ≫ V.i)).symm)

end HodgeAtoms.Stack
