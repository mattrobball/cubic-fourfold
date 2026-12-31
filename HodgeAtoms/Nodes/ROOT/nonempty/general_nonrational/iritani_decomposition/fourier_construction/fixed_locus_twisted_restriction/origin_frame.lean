module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LeftDualPerfectLocal
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack Functor.Monoidal
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "DMs" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "QuotAt" t:arg => Ideal.Quotient.mk (Ideal.span ({t} : Set _))
local notation "DivAt" t:arg => Spec (.of (_ ⧸ Ideal.span ({t} : Set _)))
local notation "IncAt" t:arg => Spec.map (CommRingCat.ofHom (QuotAt t))
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
local notation "HAt" X:arg => DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)
local notation "PB[" f "," h "," h' "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h h')

variable {N B : StackInGroupoids.{0}} (hN : IsDeligneMumford N) (hB : IsAlgebraicStack B)
  (v : St N ⟶ St B) (E : RelativeDmCotangentPresentation v)
  (hK : (E.cotangentObject hN hB).IsLE (-1))
  {R : Type} [CommRing R] (t : R) (Z : Scheme.{0})
  (n : Sch Z ⟶ St N) (b : Sch (Spec (.of R)) ⟶ St B) (l : Z ⟶ DivAt t)
  (e : n ≫ v ≅ (show Sch Z ⟶ Sch (Spec (.of R)) from schemeStackMap (l ≫ IncAt t)) ≫ b)

local notation "hZ₀" => DMs Z
local notation "hU₀" => DMs (DivAt t)
local notation "hP₀" => (DMs (Spec (.of R))).isAlgebraicStack
local notation "j₀" => (show Sch Z ⟶ Sch (Spec (.of R)) from schemeStackMap (l ≫ IncAt t))
local notation "i₀" => (show Sch (DivAt t) ⟶ Sch (Spec (.of R)) from schemeStackMap (IncAt t))
local notation "l₀" => (show Sch Z ⟶ Sch (DivAt t) from schemeStackMap l)
local notation "L₀" => (HAt N).obj (E.cotangentObject hN hB)
local notation "A₀" => PB[n,hN,hZ₀]
local notation "B₀" => PB[l₀,hU₀,hZ₀]
local notation "H₀" => HAt (schemeStack Z)
local notation "gn" => inducedEtaleRingedToposMorphism n hN hZ₀
local notation "gl" => inducedEtaleRingedToposMorphism l₀ hU₀ hZ₀

/-- A frame of the pulled back top cotangent homology, together with
its normalized principal model and the comparison on the étale chart. -/
structure BigJFixedOriginFrame where
  I : RelativeDmCotangentPresentation i₀
  a : BigJFixedPrincipalFrame t I
  J : RelativeDmCotangentPresentation j₀
  hJ : (J.cotangentObject hZ₀ hP₀).IsLE (-1)
  ξ : l₀ ≫ i₀ ≅ j₀ ≫ 𝟙 (Sch (Spec (.of R)))
  hA : IsIso (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E J).val
  hD : IsIso (RelativeDmCotangentDescent hU₀ hZ₀ hP₀ hP₀ i₀ j₀ l₀ (𝟙 _) ξ I J).val
  k : (A₀).obj L₀ ≅ (B₀).obj (comparisonIdeal (IncAt t))
  hk :
    (derivedPullbackTopHomologyIso gl _ (-1) (isLE_of_conormalTruncation a.closed)).inv ≫
      (H₀).map (RelativeDmCotangentDescent hU₀ hZ₀ hP₀ hP₀ i₀ j₀ l₀ (𝟙 _) ξ I J).val ≫
      (@inv _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ H₀ (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E J).val hA)) ≫
      (derivedPullbackTopHomologyIso gn _ (-1) hK).hom ≫ k.hom =
    (B₀).map (homologyToSingleAddEquiv _ (-1) (isLE_of_conormalTruncation a.closed) _
      (conormalTruncationMap a.closed))
  f : 𝟙_ (DifferentialStackModules (schemeStack Z)) ≅ (A₀).obj L₀
  hf :
    letI := modulePullbackMonoidal _ _ gl
    f.hom = (εIso B₀).hom ≫ (B₀).map a.f.hom ≫ k.inv

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- A regular principal equation on an étale chart gives a normalized
frame on top cotangent homology. -/
theorem bigJFixed_origin_frame (ht : IsSMulRegular R t)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) (hl : Etale l) :
    Nonempty (BigJFixedOriginFrame hN hB v E hK t Z n b l e) := by
  obtain ⟨p⟩ := (hP₀).nonempty_smoothAtlas
  let I : RelativeDmCotangentPresentation i₀ := RelativeDmCotangentPresentation.ofSmoothAtlas hU₀ hP₀ p
  let J : RelativeDmCotangentPresentation j₀ := RelativeDmCotangentPresentation.ofSmoothAtlas hZ₀ hP₀ p
  obtain ⟨a⟩ := bigJFixed_principal_data t ht I
  let ξ : l₀ ≫ i₀ ≅ j₀ ≫ 𝟙 (Sch (Spec (.of R))) :=
    eqToIso (schemeStackMap_comp_eq l (IncAt t)).symm ≪≫ (Bicategory.rightUnitor j₀).symm
  obtain ⟨hA,hD,k,hk⟩ := bigJFixed_smoothing_bridge hN hU₀ hZ₀ hB hP₀ hP₀
    (v := v) (i := i₀) (j := j₀) (n := n) (b := b) (l := l₀) (r := 𝟙 _)
    hn hb (schemeStackMap_representableEtale l)
    (isRepresentableWith_strongTrans_id (U := Spec (.of R)) (P := @Etale) (fun _ => inferInstance))
    e ξ E I J hK (comparisonIdeal (IncAt t)) a.closed
  have : IsIso (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E J).val := hA
  have hJ := Stacks.DerivedCategory.isLE_of_iso'
    (asIso (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E J).val) (-1)
    ((dmStackDerivedPullback_isTriangulated_isLE n hN hZ₀).2 (-1) _ hK)
  let := modulePullbackMonoidal _ _ gl
  refine ⟨⟨I,a,J,hJ,ξ,hA,hD,k,?_,εIso B₀ ≪≫ (B₀).mapIso a.f ≪≫ k.symm,rfl⟩⟩
  exact hk

end HodgeAtoms
