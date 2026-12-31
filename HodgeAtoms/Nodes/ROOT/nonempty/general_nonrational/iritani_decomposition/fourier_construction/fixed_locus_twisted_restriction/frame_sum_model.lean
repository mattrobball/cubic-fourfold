module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_double
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory HomologicalComplex MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))
attribute [local instance] etaleSite_hasPullbacks
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The chart point over the top open is determined by its scheme map and its fibre maps. -/
theorem conormalChart_sectionPair_unique {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (W : RelativeConeEmbeddingChart f) :
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  ∀ (pt pt' : (sectionPairPresheaf W.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt'.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt'.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) → pt = pt' := by
  intro Z hU trivialChart opensSite pt pt' hp hp'
  obtain ⟨g, eg, hg, hg'⟩ := hp
  obtain ⟨g', eg', hg₂, hg₂'⟩ := hp'
  subst g g'
  obtain ⟨i, α⟩ := pt
  obtain ⟨j, β⟩ := pt'
  dsimp only at hg hg₂
  subst i j
  have he : α.symm = β.symm := by
    apply strongTrans_iso_ext
    rintro ⟨Q⟩ ⟨⟨x⟩⟩
    have h := eq_of_heq ((hg' Q x).trans (hg₂' Q x).symm)
    simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using h
  exact congrArg (fun t => Sigma.mk _ t) (congrArg Iso.symm he)

/-- Composition with a map of targets, in a prescribed form of the composite. -/
theorem representsInDegree_comp_of_eq {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} [F.Additive] {L : DerivedCategory A ⥤ DerivedCategory B}
    {α : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q} {n : ℤ}
    {K : CochainComplex A ℤ} {M M' Y : B}
    {χ : L.obj (Q.obj K) ⟶ (singleFunctor B n).obj M} {χ' : L.obj (Q.obj K) ⟶ (singleFunctor B n).obj M'}
    (g : F.obj (K.X n) ⟶ Y) (b : Y ⟶ M) (m : M ⟶ M')
    (h : RepresentsInDegree F L α n K M χ (g ≫ b)) (e : χ ≫ (singleFunctor B n).map m = χ') :
    RepresentsInDegree F L α n K M' χ' (g ≫ b ≫ m) := by
  rw [← e, ← Category.assoc]
  exact h.comp_map m

/-- Changing the middle object of a composite by a comparison compatible with both sides. -/
theorem comp_change_target {C : Type*} [Category* C] {a b c c' d d' : C} (x : a ⟶ b) (u' : b ⟶ c')
    (u : b ⟶ c) (i : c' ⟶ c) (t' : c' ⟶ d') (t : c ⟶ d) (m : d' ⟶ d) (h : u' ≫ i = u) (h' : t' ≫ m = i ≫ t) :
    (x ≫ u' ≫ t') ≫ m = x ≫ u ≫ t := by
  rw [Category.assoc, Category.assoc, h', ← h, Category.assoc]

/-- Two models of the conormal module on a chart are isomorphic, compatibly with the conormal sections and
with the maps representing a derived arrow to the cotangent complex. -/
theorem conormalChart_model_comparison {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (P : RelativeDmCotangentPresentation f)
    {C D₀ : DifferentialStackModules X} (d' : C ⟶ D₀)
    (χ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) ⟶ P.cotangentObject hX hS)
    (W : RelativeConeEmbeddingChart f) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∀ (H H' : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelH : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U H)
    (modelH' : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U H')
    (I I' : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (cl : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj H)⟦(1 : ℤ)⟧)
    (cl' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I'.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj H')⟦(1 : ℤ)⟧),
    isChartConormalEnd W.i I H modelH cl → isChartConormalEnd W.i I' H' modelH' cl' →
    ∃ m : H' ⟶ H,
      (∀ (V : W.U.Opens) (s : ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val.obj (op V)),
        ((Sheaf.moduleDirectImage (SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U)).map m).val.app
          (op (AsSmall.equiv.functor.obj V)) (modelH'.hom.app (op V) (ULift.up s)) =
            modelH.hom.app (op V) (ULift.up s)) ∧
      ∀ b : pull.obj C ⟶ H',
        RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
        (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) H'
        (D.map χ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack f (schemeStackMap W.i)
          W.toSource W.toTarget W.overTarget.symm P I').val ≫ conormalTruncationMap cl')
        (pull.map (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ b) →
        RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
        (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) H
        (D.map χ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack f (schemeStackMap W.i)
          W.toSource W.toTarget W.overTarget.symm P I).val ≫ conormalTruncationMap cl)
        (pull.map (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ b ≫ m) := by
  intro R hU hP RU η pull D H H' modelH modelH' I I' cl cl' hI hI'
  have := W.isClosedImmersion
  have : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  obtain ⟨iso, hiso, hval⟩ :=
    isChartConormalEnd.compare W.i I' I H' H modelH' modelH cl' cl hI' hI
  refine ⟨iso.hom, hval, fun b hb => ?_⟩
  exact representsInDegree_comp_of_eq _ _ iso.hom hb (comp_change_target _ _ _ _ _ _ _
    (dmCotangentComparisonChangeTarget (f' := schemeStackMap W.i) hX hU hS hP.isAlgebraicStack
      W.toSource W.toTarget W.overTarget.symm P I' I) hiso.symm)

/-- The value of a map out of a pulled back module at the pullback of a section is the value of its
composite with a module map at the pullback of a preimage. -/
theorem etaleSectionPullbackPub_value_comp {X Y : StackInGroupoids.{0}} (φ : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) {A E : Mod(X.toSchPseudofunctor)}
    {H : Mod(Y.toSchPseudofunctor)} (α : A ⟶ E)
    (c : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism φ hX hY)).obj E ⟶ H)
    (a : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism φ hX hY)).obj A ⟶ H)
    (h : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism φ hX hY)).map α ≫ c = a)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (pt : (sectionPairPresheaf φ Z hX hY).obj (op V)) (y : A.val.obj (op Z)) :
    c.val.app (op V) (etaleSectionPullbackPub φ hX hY E Z V pt (α.val.app (op Z) y)) =
      a.val.app (op V) (etaleSectionPullbackPub φ hX hY A Z V pt y) := by
  rw [etaleSectionPullbackPub_naturality_pub, ← h]
  rfl

/-- Representatives of the restrictions of a derived arrow to two complementary summands give a
representative of the arrow which restricts to both. -/
theorem exists_joint_representative {X : StackInGroupoids.{0}}
    {A B C D E F : DifferentialStackModules X} {Z : DerivedCategory (DifferentialStackModules X)}
    {d : A ⟶ B} {d' : C ⟶ D} {d₀ : E ⟶ F}
    {ψ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶ Z}
    {χ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) ⟶ Z}
    {φ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₀ (by decide)) ⟶ Z}
    {M N M₀ N₀ : StackFiniteLocallyFreeModule X} {π : N.carrier ⟶ M.carrier} {π' : N₀.carrier ⟶ M₀.carrier}
    {e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ A.dual}
    {g : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ C.dual}
    {u : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ E.dual}
    {u' : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N₀) ≅ E.dual}
    (p : BigJFixedTermInclusion d d₀ ψ φ π e u) (q : BigJFixedTermInclusion d' d₀ χ φ π' g u')
    (hn : IsIso (biprod.desc p.neg q.neg)) (hz : IsIso (biprod.desc p.zero q.zero))
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    (G : DifferentialStackModules X ⥤ T) [G.Additive]
    (L : DerivedCategory (DifferentialStackModules X) ⥤ DerivedCategory T) [L.Additive]
    (α : Q ⋙ L ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) {H : T}
    (τ : L.obj Z ⟶ (singleFunctor T (-1)).obj H) (a : G.obj A ⟶ H) (b : G.obj C ⟶ H)
    (ha : RepresentsInDegree G L α (-1) (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) H
      (L.map ψ ≫ τ) (G.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ a))
    (hb : RepresentsInDegree G L α (-1) (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) H
      (L.map χ ≫ τ) (G.map (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ b)) :
    ∃ c : G.obj E ⟶ H, G.map p.neg ≫ c = a ∧ G.map q.neg ≫ c = b ∧
      RepresentsInDegree G L α (-1) (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₀ (by decide)) H
        (L.map φ ≫ τ) (G.map (doubleXIso₀ d₀ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ c) :=
  RepresentsInDegree.double_sum G L α p.neg q.neg p.zero q.zero p.comm q.comm hn hz (L.map φ ≫ τ) a b
    (by rw [← Category.assoc, ← L.map_comp, p.arrow]; exact ha)
    (by rw [← Category.assoc, ← L.map_comp, q.arrow]; exact hb)

end HodgeAtoms
