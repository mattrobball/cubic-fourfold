module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

/-!
# Base change of the conormal end of a model of the cotangent complex

The cotangent map of a square of ringed topoi is compatible with the identifications of the two
truncated cotangent complexes with `I/I²` in degree `-1`, on any models of the two complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The formal part: two squares pasted along a functor. -/
private theorem end_assembly {𝓓 𝓓' : Type*} [Category* 𝓓] [Category* 𝓓'] (F : 𝓓 ⥤ 𝓓')
    {X₀ X Y Z : 𝓓} {X' Y' Z' V V' : 𝓓'} (a : X₀ ⟶ X) (t : X ⟶ Y) (n : Y ⟶ Z)
    (k : F.obj X ⟶ X') (t' : X' ⟶ Y') (n' : Y' ⟶ Z') (q : F.obj Y ⟶ V) (q' : F.obj Z ⟶ V')
    (ν : V ⟶ V') (c : V ⟶ Y') (μ : V' ⟶ Z') (h₁ : k ≫ t' = F.map t ≫ q ≫ c)
    (h₂ : F.map n ≫ q' = q ≫ ν) (h₃ : ν ≫ μ = c ≫ n') :
    (F.map a ≫ k) ≫ t' ≫ n' = F.map (a ≫ t ≫ n) ≫ q' ≫ μ := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₂, h₃, reassoc_of% h₁]

section Ringed

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- **Base change of the conormal end.** Take a square of ringed topoi, models `L`, `L'` of the two
cotangent complexes and a map `d` which is the cotangent map of the square on these models. Let the
truncations of `L`, `L'` be identified with modules `M`, `M'` in degree `-1` through the classes of
sections of the kernels. Then `d` is compatible with these identifications and with the map which
sends the class of a section of the kernel to the class of its image. -/
theorem exists_conormalEnd_baseChange
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    (l : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ≅ L)
    (l' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ') ≅ L')
    (d : (ringedToposTotalLeftPullback B B' g).obj L ⟶ L')
    (hd : (ringedToposTotalLeftPullback B B' g).map l.hom ≫ d ≫ l'.inv =
      ringedToposCotangentMap φ φ' g a comm)
    {M : SheafOfModules.{u + 1} (ringCatSheaf B)} {M' : SheafOfModules.{u + 1} (ringCatSheaf B')}
    {closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧}
    {closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj L' ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧}
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e')
    (m : cotangentKernelInQuotientRing φ ≅ M) (m' : cotangentKernelInQuotientRing φ' ≅ M')
    (hclosed : closed.hom = (DerivedCategory.TStructure.t.truncGE (-1)).map l.inv ≫
      e.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m.hom)⟦(1 : ℤ)⟧')
    (hclosed' : closed'.hom = (DerivedCategory.TStructure.t.truncGE (-1)).map l'.inv ≫
      e'.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m'.hom)⟦(1 : ℤ)⟧') :
    ∃ c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ',
      (∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (c.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
            cotangentKernelSectionClass φ' s') ∧
      d ≫ conormalTruncationMap closed' =
        (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap closed) ≫
          ringedToposSinglePullbackComparison g (-1) M ≫
          (DerivedCategory.singleFunctor _ (-1)).map
            ((modulePullback B B' g).map m.inv ≫ c ≫ m'.hom) := by
  obtain ⟨c, hc, hsq⟩ := exists_conormalTruncationMap_baseChange φ φ' g a comm he he'
  refine ⟨c, hc, ?_⟩
  have h₁ := conormalTruncationMap_of_iso e closed _ m.hom hclosed
  have h₁' := conormalTruncationMap_of_iso e' closed' _ m'.hom hclosed'
  have h₃ := ((Iso.inv_comp_eq ((ringedToposTotalLeftPullback B B' g).mapIso l)).mpr hd.symm).symm
  refine (congrArg (fun z => d ≫ z) h₁').trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ _) h₃).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => z ≫ _)
    (congrArg (ringedToposTotalLeftPullback B B' g).map h₁)).symm
  refine end_assembly (ringedToposTotalLeftPullback B B' g)
    _ _ _ _ _ _ _ _ _ _ _ hsq (singleComparison_naturality g (-1) m.hom) ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Ringed

end HodgeAtoms.Stack
