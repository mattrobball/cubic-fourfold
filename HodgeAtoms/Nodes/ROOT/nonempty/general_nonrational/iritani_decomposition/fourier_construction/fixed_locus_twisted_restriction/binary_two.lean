module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.bundle_dual
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.def.chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "SumB" => stackFiniteLocallyFree_biprod
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The two separately pulled complexes on the common stack present the
pullback of the sum on the tower, with the specified order of the terms. -/
theorem bigJFixed_binary_two {D Z X Y : StackInGroupoids.{0}}
    (inc : StackInGroupoids.Hom D Z) (p : StackInGroupoids.Hom Z X) (q : StackInGroupoids.Hom Z Y)
    (A B : StackFiniteLocallyFreeModule X) (U V : StackFiniteLocallyFreeModule Y)
    {K L : CochainComplex (DifferentialStackModules D) ℤ}
    (h : Two[K,PB (inc.vcomp p) A,PB (inc.vcomp p) B])
    (g : Two[L,PB (inc.vcomp q) U,PB (inc.vcomp q) V]) :
    ∃ C : CochainComplex (DifferentialStackModules D) ℤ,
      Two[C,PB inc (SumB (PB p A) (PB q U)),PB inc (SumB (PB p B) (PB q V))] ∧
      Nonempty (DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj K ⊞ DerivedCategory.Q.obj L) := by
  let C := K ⊞ L
  let e (i : ℤ) : C.X i ≅ K.X i ⊞ L.X i :=
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) i).mapBiprod K L
  have hz (i : ℤ) (a : IsZero (K.X i)) (b : IsZero (L.X i)) : IsZero (C.X i) := by
    refine IsZero.of_iso ?_ (e i)
    rw [IsZero.iff_id_eq_zero]
    exact biprod.hom_ext _ _ (a.eq_of_tgt _ _) (b.eq_of_tgt _ _)
  have term (i : ℤ) (M : StackFiniteLocallyFreeModule X) (N : StackFiniteLocallyFreeModule Y)
      (f : FLF[K.X i]) (s : FLF[L.X i])
      (a : Nonempty (EtaleOf (PB (inc.vcomp p) M) ≅ (K.X i).dual))
      (b : Nonempty (EtaleOf (PB (inc.vcomp q) N) ≅ (L.X i).dual)) :
      FLF[C.X i] ∧ Nonempty (EtaleOf (PB inc (SumB (PB p M) (PB q N))) ≅ (C.X i).dual) := by
    refine ⟨(SheafOfModules.isFiniteLocallyFree (ringCatSheaf
      (structureSheafCommRing D.toSchPseudofunctor))).prop_of_iso (e i).symm
        (isFiniteLocallyFree_biprod (structureSheafCommRing D.toSchPseudofunctor) f s), ?_⟩
    let R := SheafOfModules.restrictScalars (structureSheafComparison D).hom
    let P := PB inc (PB p M)
    let Q := PB inc (PB q N)
    have := isIso_lift_toEtale_biprod P Q
    obtain ⟨j,_⟩ := exists_dual_biprod_iso (A := K.X i) (P := L.X i)
      (R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst P Q)))
      (R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd P Q)))
      (R.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (stackFiniteLocallyFree_pullbackCompIso inc p M)) ≪≫ a.some)
      (R.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (stackFiniteLocallyFree_pullbackCompIso inc q N)) ≪≫ b.some)
    exact ⟨R.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
      (stackFiniteLocallyFree_pullback_biprod inc (PB p M) (PB q N)).some) ≪≫ j ≪≫
      SheafOfModules.dualIso (R := structureSheafCommRing D.toSchPseudofunctor) (e i).symm⟩
  obtain ⟨a,b,c,d,u,v⟩ := h
  obtain ⟨a',b',c',d',u',v'⟩ := g
  obtain ⟨r,w⟩ := term (-1) A U c c' u u'
  obtain ⟨s,t⟩ := term 0 B V d d' v v'
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (DerivedCategory.Q (C := DifferentialStackModules D))
  exact ⟨C,⟨(C.isStrictlyGE_iff _).2 (fun i hi => hz i
    ((K.isStrictlyGE_iff _).1 a i hi) ((L.isStrictlyGE_iff _).1 a' i hi)),
    (C.isStrictlyLE_iff _).2 (fun i hi => hz i
    ((K.isStrictlyLE_iff _).1 b i hi) ((L.isStrictlyLE_iff _).1 b' i hi)),
    r,s,w,t⟩, ⟨DerivedCategory.Q.mapBiprod K L⟩⟩

end HodgeAtoms.Stack
