module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option quotPrecheck false in
local notation "D[" X "]" => DerivedCategory (SheafOfModules.{1}
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))))
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Under an invertible base change comparison a local splitting induces
an epimorphism after any further functor, in particular after homology. -/
theorem epi_map_of_baseChange_split
    {C D E V W : Type*} [Category C] [Category D] [Category E] [Category V] [Category W]
    {R : C ⥤ D} {L : D ⥤ V} {L' : C ⥤ E} {R' : E ⥤ V}
    (η : R ⋙ L ⟶ L' ⋙ R') (J : V ⥤ W) {a b : C} (g : a ⟶ b)
    (ha : IsIso (η.app a)) (hb : IsIso (η.app b))
    (hs : IsSplitEpi (L'.map g)) : Epi (J.map (L.map (R.map g))) := by
  have he : Epi (J.map (η.app a ≫ (L' ⋙ R').map g)) := by
    simp only [Functor.comp_map, Functor.map_comp]
    infer_instance
  rw [← η.naturality, J.map_comp] at he
  exact (epi_comp_iff_of_isIso _ _).mp he

/-- Under an invertible base change comparison a local splitting of a morphism
gives a local splitting of its direct image. -/
theorem isSplitEpi_map_of_baseChange_split
    {C D E V : Type*} [Category C] [Category D] [Category E] [Category V]
    {R : C ⥤ D} {L : D ⥤ V} {L' : C ⥤ E} {R' : E ⥤ V}
    (η : R ⋙ L ⟶ L' ⋙ R') {a b : C} (g : a ⟶ b)
    (ha : IsIso (η.app a)) (hb : IsIso (η.app b))
    (hs : IsSplitEpi (L'.map g)) : IsSplitEpi (L.map (R.map g)) := by
  have h : L.map (R.map g) = η.app a ≫ R'.map (L'.map g) ≫ inv (η.app b) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact η.naturality g
  rw [h]
  infer_instance

/-- A splitting after pulling the family back to a member of an étale cover
of the base splits the direct image on that member. -/
theorem isSplitEpi_directImage_of_chart_split
    {X S : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (hp : IsProperStack f)
    (hf : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) S),
      ∃ (R : SpaceRep f v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {A B : D[X]} (g : A ⟶ B)
    (ha : ∃ n : ℤ, A.IsLE n)
    (hqa : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj A).IsQuasicoherent)
    (hb : ∃ n : ℤ, B.IsLE n)
    (hqb : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj B).IsQuasicoherent)
    {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (ct : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack T)))
    (dt : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack T))
    (hsplit : ∀ (hP : IsDeligneMumford (twoFibreProductStack f t)),
      let p := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t
      IsSplitEpi ((dmStackDerivedPullback p hX hP).map g)) :
    IsSplitEpi ((dmStackDerivedPullback t hS dm(T)).map
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).map g)) := by
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) t := by
    refine ⟨ht.1, ht.2.1, ?_⟩
    intro U u
    obtain ⟨P, π, hπ⟩ := ht.2.2 U u
    let _ := hπ
    exact ⟨P, π, inferInstance⟩
  obtain ⟨-, -, -, -, hP, -, -, hiso⟩ := dmDerivedFlatBaseChange_isIso f t hX hS dm(T)
    cx cs dx ds ct dt hp hf hfp hsch hflat
  exact isSplitEpi_map_of_baseChange_split (dmDerivedBaseChangeComparison f t hX hS dm(T) hP)
    g (hiso A ha hqa) (hiso B hb hqb) (hsplit hP)

/-- A splitting after pulling the family back to each member of an étale cover
of the base makes the pushforward surjective on all homology sheaves. -/
theorem epi_homology_directImage_of_chart_split
    {X S : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (hp : IsProperStack f)
    (hf : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) S),
      ∃ (R : SpaceRep f v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {A B : D[X]} (g : A ⟶ B)
    (ha : ∃ n : ℤ, A.IsLE n)
    (hqa : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj A).IsQuasicoherent)
    (hb : ∃ n : ℤ, B.IsLE n)
    (hqb : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj B).IsQuasicoherent)
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) S)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology S.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    (hsplit : ∀ i (hP : IsDeligneMumford (twoFibreProductStack f (t i))),
      let p := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (t i)
      IsSplitEpi ((dmStackDerivedPullback p hX hP).map g))
    (n : ℤ) :
    Epi ((DerivedCategory.homologyFunctor _ n).map
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).map g)) := by
  apply epi_homology_of_etaleSchemeCover hS _ n T t ht hcov
  intro i
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) (t i) := by
    refine ⟨(ht i).1, (ht i).2.1, ?_⟩
    intro U u
    obtain ⟨P, π, hπ⟩ := (ht i).2.2 U u
    let _ := hπ
    exact ⟨P, π, inferInstance⟩
  obtain ⟨-, -, -, -, hP, -, -, hiso⟩ := dmDerivedFlatBaseChange_isIso f (t i) hX hS dm(T i)
    cx cs dx ds (ct i) (dt i) hp hf hfp hsch hflat
  exact epi_map_of_baseChange_split (dmDerivedBaseChangeComparison f (t i) hX hS dm(T i) hP)
    (DerivedCategory.homologyFunctor _ n) g (hiso A ha hqa) (hiso B hb hqb) (hsplit i hP)

end HodgeAtoms.Stack
