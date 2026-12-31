module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_finite_products
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.Algebra.Homology.ShortComplex.Limit
import StacksFrontier.Homology.Injectives.Sheaf.InternalHomExact
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasExt.standard siteCechTotalComplexShape
attribute [local instance]
  _root_.HodgeAtoms.instPreservesZeroMorphismsSheafAddCommGrpCatFunctorOppositeWithTerminalSiteCechPresheaf

set_option quotPrecheck false

local notation "SiteCat" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

local notation "J" X => (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
local notation "R" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (J X) RingCat)

/-- Step β: if every row coaugmentation of the flipped bicomplex is a quasi-isomorphism, then
any map into the total complex of the unflipped bicomplex with the stated `(p, 0)` components
is a quasi-isomorphism. The sign from flipping in bidegree `(p, 0)` is `(-1)^(p * 0) = 1`. -/
private theorem siteCechBeta_quasiIso_of_rows
    {B : HomologicalComplex₂ AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {E : CochainComplex AddCommGrpCat.{u + 1} ℕ}
    {η : E ⟶ B.flip.X 0} {hη : η ≫ B.flip.d 0 1 = 0}
    {b : E ⟶ B.total (ComplexShape.up ℕ)}
    (hb : ∀ p : ℕ, b.f p =
      η.f p ≫ B.ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p))
    (hrows : ∀ p : ℕ, QuasiIso (B.flip.rowCoaugmentation η hη p)) :
    QuasiIso b := by
  have htot : QuasiIso (B.flip.totalCoaugmentation η hη) :=
    HomologicalComplex₂.quasiIso_totalCoaugmentation B.flip η hη hrows
  have hb_eq : b = B.flip.totalCoaugmentation η hη ≫
      (B.totalFlipIso (ComplexShape.up ℕ)).hom := by
    ext p : 1
    rw [hb p, HomologicalComplex.comp_f, HomologicalComplex₂.totalCoaugmentation_f,
      Category.assoc, B.ιTotal_totalFlipIso_f_hom]
    simp [ComplexShape.σ_up_ℕ]
  rw [hb_eq]
  haveI := htot
  infer_instance

/-- If `G` is acyclic on the slice over `Y`, the homology of global sections on the slice
of any injective resolution of `G.over Y` vanishes in positive degrees. -/
private theorem siteCechOverAcyclic_globalSectionsHomology_isZero
    (X : AlgSpace.{u}) (Y : SiteCat X)
    (G : Sheaf (J X) AddCommGrpCat.{u + 1})
    (RI : InjectiveResolution (G.over Y))
    (h : ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H (G.over Y) q))
    (n : ℕ) (hn : 0 < n) :
    IsZero ((((Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj RI.cocomplex).homology n) := by
  haveI : Subsingleton (Sheaf.H (G.over Y) n) := h n hn
  have hext := RI.homologyLinearCoyonedaEquiv (k := ℤ)
    (X := (constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n
  haveI : Subsingleton
      (↥((RI.linearCoyonedaComplex ℤ
        ((constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).homology n)) :=
    ⟨fun a b => hext.injective (Subsingleton.elim _ _)⟩
  have hL : IsZero ((RI.linearCoyonedaComplex ℤ
      ((constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).homology n) :=
    ModuleCat.isZero_of_subsingleton _
  have hforget : IsZero ((forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).obj
      ((RI.linearCoyonedaComplex ℤ
        ((constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).homology n)) := by
    haveI : Subsingleton ↥((forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).obj
        ((RI.linearCoyonedaComplex ℤ
          ((constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).homology n)) := by
      show Subsingleton ↥((RI.linearCoyonedaComplex ℤ
        ((constantSheaf ((J X).over Y) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).homology n)
      infer_instance
    exact AddCommGrpCat.isZero_of_subsingleton _
  have hiso := HodgeAtoms.siteGlobalSectionsHomologyIso.{u + 1, u + 1, u + 1} RI.cocomplex n
  exact IsZero.of_iso hforget hiso

/-- Per-object evaluation input: if `G` is acyclic on the slice over `Y`, then applying
sections at `Y` to an injective resolution of `G` is a quasi-isomorphism. -/
private theorem siteCechOverAcyclic_sections_quasiIso
    (X : AlgSpace.{u}) (Y : SiteCat X)
    (G : Sheaf (J X) AddCommGrpCat.{u + 1})
    (I : InjectiveResolution G)
    (h : ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H (G.over Y) q)) :
    QuasiIso ((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
      (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) := by
  haveI : ((J X).overPullback AddCommGrpCat.{u + 1} Y).PreservesInjectiveObjects := by
    constructor
    intro Z hZ
    haveI := hZ
    exact Stacks.overPullback_preservesInjective (J X) Y Z
  haveI : PreservesFiniteLimits
      ((sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y)) := by
    show PreservesFiniteLimits (sheafToPresheaf (J X) AddCommGrpCat.{u + 1} ⋙
      (evaluation _ _).obj (Opposite.op Y))
    infer_instance
  -- The slice injective resolution obtained by applying restriction to `I`.
  let I' : InjectiveResolution (G.over Y) :=
    Functor.mapInjectiveResolution
      ((J X).overPullback AddCommGrpCat.{u + 1} Y) I
  have hI'c : I'.cocomplex =
      (((J X).overPullback AddCommGrpCat.{u + 1} Y).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex := rfl
  -- Global sections on the slice, after restriction, are sections at `Y`.
  have hT : IsTerminal (Over.mk (𝟙 Y)) := Over.mkIdTerminal
  let α : ((J X).overPullback AddCommGrpCat.{u + 1} Y) ⋙
        Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1} ≅
      (sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y) :=
    (Functor.isoWhiskerLeft _
        (Sheaf.ΓNatIsoSheafSections ((J X).over Y) AddCommGrpCat.{u + 1} hT)) ≪≫
      NatIso.ofComponents (fun H => Iso.refl _) (by
        intro H H' φ
        ext x
        rfl)
  -- The homology of global sections of `I'` vanishes in positive degrees.
  have hΓzero : ∀ n : ℕ, 0 < n → IsZero
      ((((Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I'.cocomplex).homology n) := fun n hn =>
    siteCechOverAcyclic_globalSectionsHomology_isZero X Y G I' h n hn
  -- Hence the homology of sections at `Y` of `I` vanishes in positive degrees.
  have htarget : ∀ n : ℕ, 0 < n → IsZero
      (((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
        (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homology n) := by
    intro n hn
    let eα := (NatIso.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
    let ecomp := (Functor.mapHomologicalComplexCompIso
      (F := (J X).overPullback AddCommGrpCat.{u + 1} Y)
      (G := Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1})
      (H := ((J X).overPullback AddCommGrpCat.{u + 1} Y) ⋙
        Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1})
      (Iso.refl _) (ComplexShape.up ℕ)).app I.cocomplex
    have hΓn : IsZero
        ((((Sheaf.Γ ((J X).over Y) AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
          ((((J X).overPullback AddCommGrpCat.{u + 1} Y).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex)).homology n) := by
      rw [← hI'c]
      exact hΓzero n hn
    exact IsZero.of_iso hΓn
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) n).mapIso
        ((ecomp ≪≫ eα).symm))
  -- The homology of the sections of the single complex vanishes away from degree `0`.
  have hsource : ∀ n : ℕ, n ≠ 0 → IsZero
      (((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
        (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((CochainComplex.single₀ (Sheaf (J X) AddCommGrpCat.{u + 1})).obj G)).homology n) := by
    intro n hn
    have hz : 𝟙 (((CochainComplex.single₀ (Sheaf (J X) AddCommGrpCat.{u + 1})).obj G).X n) = 0 :=
      (IsZero.iff_id_eq_zero _).mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 G n hn)
    have hXn : IsZero (((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
        (Opposite.op Y)).obj
        (((CochainComplex.single₀ (Sheaf (J X) AddCommGrpCat.{u + 1})).obj G).X n)) := by
      rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, hz]
      simp
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ hXn
  -- In degree `0`, sections at `Y` preserve the left homology of the augmentation.
  haveI := I.quasiIso
  have h0 : QuasiIsoAt ((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
        (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) 0 := by
    rw [quasiIsoAt_iff]
    have hpres : ∀ K : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ,
        ((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
          (Opposite.op Y)).PreservesLeftHomologyOf (K.sc 0) := by
      intro K
      have hf0 : (K.sc 0).f = 0 := by
        show K.d ((ComplexShape.up ℕ).prev 0) 0 = 0
        rw [CochainComplex.prev_nat_zero]
        exact K.shape 0 0 (by simp)
      refine ⟨fun h => { g := inferInstance, f' := ?_ }⟩
      refine preservesCokernel_zero' _ _ ?_
      apply (cancel_mono h.i).mp
      simp only [h.f'_i, hf0, zero_comp]
    haveI := hpres (((CochainComplex.single₀ (Sheaf (J X) AddCommGrpCat.{u + 1})).obj G))
    haveI := hpres I.cocomplex
    haveI : ShortComplex.QuasiIso
        ((HomologicalComplex.shortComplexFunctor _ _ 0).map I.ι) :=
      (quasiIsoAt_iff I.ι 0).mp inferInstance
    have hscmap : ShortComplex.QuasiIso
        ((Functor.mapShortComplex
          ((sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y))).map
          ((HomologicalComplex.shortComplexFunctor _ _ 0).map I.ι)) :=
      ShortComplex.quasiIso_map_of_preservesLeftHomology _ _
    have heq : ((HomologicalComplex.shortComplexFunctor _ _ 0).map
          ((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y)).mapHomologicalComplex
            (ComplexShape.up ℕ)).map I.ι)) =
        ((Functor.mapShortComplex
          ((sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y))).map
          ((HomologicalComplex.shortComplexFunctor _ _ 0).map I.ι)) := by
      ext <;> simp
    rw [heq]
    exact hscmap
  refine ⟨fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact h0
  · refine (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    have hsrc0 := hsource n hn
    have htgt0 := htarget n (Nat.pos_of_ne_zero hn)
    exact ⟨⟨0, IsZero.eq_of_src hsrc0 _ _, IsZero.eq_of_tgt htgt0 _ _⟩⟩

/-- Transport of `siteCechOverAcyclic_sections_quasiIso` along an isomorphism
`WithTerminal.incl.obj Y ≅ Z`: evaluating the extended presheaf at `Z` still sends
`I.ι` to a quasi-isomorphism, given vanishing over `Y`. -/
private theorem siteCechOverAcyclic_withTerminal_sections_quasiIso
    (X : AlgSpace.{u}) (Y : SiteCat X) (Z : WithTerminal (SiteCat X))
    (e : WithTerminal.incl.obj Y ≅ Z)
    (G : Sheaf (J X) AddCommGrpCat.{u + 1})
    (I : InjectiveResolution G)
    (h : ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H (G.over Y) q)) :
    QuasiIso (((siteCechPresheaf ⋙
        (evaluation (WithTerminal (SiteCat X))ᵒᵖ AddCommGrpCat.{u + 1}).obj
          (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) := by
  haveI : QuasiIso ((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
        (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) :=
    siteCechOverAcyclic_sections_quasiIso X Y G I h
  let β : (siteCechPresheaf ⋙
        (evaluation (WithTerminal (SiteCat X))ᵒᵖ AddCommGrpCat.{u + 1}).obj
          (Opposite.op Z)) ≅
      (sheafSections (J X) AddCommGrpCat.{u + 1}).obj (Opposite.op Y) :=
    Functor.isoWhiskerLeft _ ((evaluation _ _).mapIso e.op)
  let γ := NatIso.mapHomologicalComplex β (ComplexShape.up ℕ)
  have hArrow : Arrow.mk (((siteCechPresheaf ⋙
          (evaluation (WithTerminal (SiteCat X))ᵒᵖ AddCommGrpCat.{u + 1}).obj
            (Opposite.op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) ≅
      Arrow.mk ((((sheafSections (J X) AddCommGrpCat.{u + 1}).obj
          (Opposite.op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) :=
    Arrow.isoMk (γ.app _) (γ.app _) (γ.hom.naturality I.ι).symm
  exact quasiIso_of_arrow_mk_iso _ _ hArrow.symm

/-- Evaluation in Čech degree `p` of the degreewise extension-and-Čech map induced by a
morphism `f` of complexes of sheaves is a quasi-isomorphism when every coordinate map,
after evaluation at the corresponding finite product of cover members, is one. -/
private theorem siteCechDegreewise_quasiIso_of_coordinates
    (X : AlgSpace.{u}) {ι : Type (u + 1)} (U : ι → SiteCat X)
    [HasFiniteProducts (WithTerminal (SiteCat X))]
    (p : ℕ)
    {K L : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ}
    (f : K ⟶ L)
    (hcoord : ∀ t : Fin (p + 1) → ι,
      QuasiIso ((((siteCechPresheaf ⋙
          (evaluation (WithTerminal (SiteCat X))ᵒᵖ AddCommGrpCat.{u + 1}).obj
            (Opposite.op (∏ᶜ ((WithTerminal.incl.obj ∘ U) ∘ t)))).mapHomologicalComplex
          (ComplexShape.up ℕ)).map f))) :
    QuasiIso (((HomologicalComplex.eval AddCommGrpCat.{u + 1}
        (ComplexShape.up ℕ) p).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (((siteCechPresheaf ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ U)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map f)) := by
  let fam : ι → WithTerminal (SiteCat X) := WithTerminal.incl.obj ∘ U
  let ext : Sheaf (J X) AddCommGrpCat.{u + 1} ⥤
      (WithTerminal (SiteCat X))ᵒᵖ ⥤ AddCommGrpCat.{u + 1} := siteCechPresheaf
  let D : Sheaf (J X) AddCommGrpCat.{u + 1} ⥤ CochainComplex AddCommGrpCat.{u + 1} ℕ :=
    ext ⋙ cechComplexFunctor fam
  let Ev : (Fin (p + 1) → ι) → (Sheaf (J X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1}) :=
    fun t => ext ⋙ (evaluation (WithTerminal (SiteCat X))ᵒᵖ AddCommGrpCat.{u + 1}).obj
      (Opposite.op (∏ᶜ (fam ∘ t)))
  let coord : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ →
      (Fin (p + 1) → ι) → CochainComplex AddCommGrpCat.{u + 1} ℕ :=
    fun M t => ((Ev t).mapHomologicalComplex (ComplexShape.up ℕ)).obj M
  let evalC : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ →
      CochainComplex AddCommGrpCat.{u + 1} ℕ :=
    fun M => ((HomologicalComplex.eval AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) p).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj ((D.mapHomologicalComplex (ComplexShape.up ℕ)).obj M)
  let eprod : ∀ (M : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ) (q : ℕ),
      (∏ᶜ fun t => coord M t).X q ≅ ∏ᶜ fun t => (coord M t).X q :=
    fun M q => asIso (piComparison
      (HomologicalComplex.eval AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) q)
      (fun t => coord M t))
  have eprod_hom_π : ∀ (M : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ) (q : ℕ)
      (t : Fin (p + 1) → ι),
      (eprod M q).hom ≫ Pi.π (fun t => (coord M t).X q) t =
        (Pi.π (fun t => coord M t) t).f q := by
    intro M q t
    exact piComparison_comp_π _ _ t
  have eprod_inv_π : ∀ (M : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ) (q : ℕ)
      (t : Fin (p + 1) → ι),
      (eprod M q).inv ≫ (Pi.π (fun t => coord M t) t).f q =
        Pi.π (fun t => (coord M t).X q) t := by
    intro M q t
    rw [← eprod_hom_π M q t]
    simp
  let hkey : ∀ M : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ,
      evalC M ≅ ∏ᶜ fun t => coord M t := fun M =>
    HomologicalComplex.Hom.isoOfComponents
      (fun q => TauCeti.CategoryTheory.cechXIso fam (ext.obj (M.X q)) p ≪≫ (eprod M q).symm)
      (by
        intro q q' hrel
        apply (cancel_mono (eprod M q').hom).mp
        apply Pi.hom_ext
        intro t
        have hπcomm := (Pi.π (fun t => coord M t) t).comm q q'
        have hdcoord : (coord M t).d q q' =
            (ext.map (M.d q q')).app (Opposite.op (∏ᶜ (fam ∘ t))) := rfl
        have hdeval : (evalC M).d q q' = (D.map (M.d q q')).f p := rfl
        have hinv : ∀ {Z : AddCommGrpCat.{u + 1}} (h : (coord M t).X q ⟶ Z),
            (eprod M q).inv ≫ (Pi.π (fun t => coord M t) t).f q ≫ h =
              Pi.π (fun t => (coord M t).X q) t ≫ h := by
          intro Z h
          rw [← Category.assoc, eprod_inv_π]
        have hcech := TauCeti.CategoryTheory.cechComplexFunctor_map_f_comp_cechXIso_hom_π
          fam (ext.map (M.d q q')) p t
        simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, eprod_hom_π, ← hπcomm,
          hdeval, hinv, eprod_inv_π]
        rw [hdcoord]
        exact hcech.symm)
  have hArrow : Arrow.mk (((HomologicalComplex.eval AddCommGrpCat.{u + 1}
        (ComplexShape.up ℕ) p).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f)) ≅
      Arrow.mk (Limits.Pi.map (fun t => ((Ev t).mapHomologicalComplex (ComplexShape.up ℕ)).map f)) :=
    Arrow.isoMk (hkey K) (hkey L) (by
      symm
      ext q : 1
      apply (cancel_mono (eprod L q).hom).mp
      apply Pi.hom_ext
      intro t
      have hkeyf : ∀ (M : CochainComplex (Sheaf (J X) AddCommGrpCat.{u + 1}) ℕ) (q : ℕ),
          (hkey M).hom.f q =
            (TauCeti.CategoryTheory.cechXIso fam (ext.obj (M.X q)) p).hom ≫
              (eprod M q).inv := fun M q => rfl
      have hevalf : (((HomologicalComplex.eval AddCommGrpCat.{u + 1}
            (ComplexShape.up ℕ) p).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((D.mapHomologicalComplex (ComplexShape.up ℕ)).map f)).f q =
          (D.map (f.f q)).f p := rfl
      have hcoordf : (((Ev t).mapHomologicalComplex (ComplexShape.up ℕ)).map f).f q =
          (ext.map (f.f q)).app (Opposite.op (∏ᶜ (fam ∘ t))) := rfl
      have hPimap : (Limits.Pi.map (fun t => ((Ev t).mapHomologicalComplex
            (ComplexShape.up ℕ)).map f)).f q ≫
            (Pi.π (fun t => coord L t) t).f q =
          (Pi.π (fun t => coord K t) t).f q ≫
            (((Ev t).mapHomologicalComplex (ComplexShape.up ℕ)).map f).f q := by
        have h := congrArg (fun ψ => ψ.f q)
          (Limits.Pi.map_π (fun t => ((Ev t).mapHomologicalComplex (ComplexShape.up ℕ)).map f) t)
        simp only [HomologicalComplex.comp_f] at h
        exact h
      have hinvK : ∀ {Z : AddCommGrpCat.{u + 1}} (h : (coord K t).X q ⟶ Z),
          (eprod K q).inv ≫ (Pi.π (fun t => coord K t) t).f q ≫ h =
            Pi.π (fun t => (coord K t).X q) t ≫ h := by
        intro Z h
        rw [← Category.assoc, eprod_inv_π]
      have hcech := TauCeti.CategoryTheory.cechComplexFunctor_map_f_comp_cechXIso_hom_π
        fam (ext.map (f.f q)) p t
      simp only [Arrow.mk_hom, HomologicalComplex.comp_f, Category.assoc, hkeyf, eprod_hom_π,
        hevalf, hPimap, hinvK, eprod_inv_π]
      rw [hcoordf]
      exact hcech)
  haveI : QuasiIso (Limits.Pi.map (fun t => ((Ev t).mapHomologicalComplex
      (ComplexShape.up ℕ)).map f)) :=
    TauCeti.quasiIso_pi_map _ (fun t => hcoord t)
  exact quasiIso_of_arrow_mk_iso _ _ hArrow.symm

/-- On every affine étale cover of a separated algebraic space, the site Čech comparison is an
isomorphism when the quasi-coherent coefficients are acyclic on its affine intersections. -/
@[blueprint "site_cech_comparison_is_iso_of_acyclic"]
theorem siteCechComparisonIsIsoOfAcyclic
    (T : Scheme.{u}) [IsAffine T] (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj T) (hg : HodgeAtoms.Stack.IsSeparatedHom g.hom)
    (F : SheafOfModules.{u + 1} (R X))
    (hF : (SheafOfModules.isQuasicoherent (R X)) F)
    (hAcyclic :
      let C := SiteCat X
      letI : HasFiniteProducts (WithTerminal C) :=
        HodgeAtoms.Stack.schemeObjectSite_withTerminal_hasFiniteProducts X
      let K := J X
      letI : HasSheafify K AddCommGrpCat.{u + 1} := by infer_instance
      letI : HasGlobalSectionsFunctor K AddCommGrpCat.{u + 1} := by infer_instance
      letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) :=
        hasExt_of_enoughInjectives _
      let incl : C ⥤ WithTerminal C := WithTerminal.incl
      let U := fun (V : FormalCoproduct.{u + 1} C) => incl.obj ∘ V.obj
      let A := fun (V : FormalCoproduct.{u + 1} C) =>
        K.CoversTop V.obj ∧ ∀ i, IsAffine (V.obj i).U
      let underlying : SheafOfModules.{u + 1} (R X) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
        SheafOfModules.toSheaf (R X)
      ∀ (V : FormalCoproduct.{u + 1} C), A V →
        ∀ (p : ℕ) (t : Fin (p + 1) → V.I),
          ∃ Y : C, Nonempty (incl.obj Y ≅ ∏ᶜ (U V ∘ t)) ∧
            IsAffine Y.U ∧ ∀ q : ℕ, 0 < q → Subsingleton
              (Sheaf.H ((underlying.obj F).over Y) q)) :
    let C := SiteCat X
    letI : HasFiniteProducts (WithTerminal C) :=
      HodgeAtoms.Stack.schemeObjectSite_withTerminal_hasFiniteProducts X
    let K := J X
    letI : HasSheafify K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasGlobalSectionsFunctor K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let U := fun (V : FormalCoproduct.{u + 1} C) => incl.obj ∘ V.obj
    let A := fun (V : FormalCoproduct.{u + 1} C) =>
      K.CoversTop V.obj ∧ ∀ i, IsAffine (V.obj i).U
    let underlying : SheafOfModules.{u + 1} (R X) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (R X)
    ∀ (V : FormalCoproduct.{u + 1} C) (hV : A V),
      ∀ n, IsIso
        (AddCommGrpCat.ofHom
          (siteCechToSheafCohomology.{u + 1, 0} V.obj hV.1
            (underlying.obj F) n)) := by
  intro C K incl U A underlying V hV n
  letI : HasFiniteProducts (WithTerminal C) :=
    HodgeAtoms.Stack.schemeObjectSite_withTerminal_hasFiniteProducts X
  letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  let G : Sheaf (J X) AddCommGrpCat.{u + 1} := underlying.obj F
  let I : InjectiveResolution G := injectiveResolution G
  let c := ComplexShape.up ℕ
  let D : Sheaf (J X) AddCommGrpCat.{u + 1} ⥤ CochainComplex AddCommGrpCat.{u + 1} ℕ :=
    siteCechPresheaf ⋙ cechComplexFunctor (WithTerminal.incl.obj ∘ V.obj)
  let B := HomologicalComplex₂.flip ((D.mapHomologicalComplex c).obj I.cocomplex)
  let η : D.obj G ⟶ B.flip.X 0 := D.map (I.ι.f 0)
  have hη : η ≫ B.flip.d 0 1 = 0 := by
    show D.map (I.ι.f 0) ≫ D.map (I.cocomplex.d 0 1) = 0
    rw [← D.map_comp, I.ι_f_zero_comp_complex_d, D.map_zero]
  have hdeg : ∀ p : ℕ, QuasiIso (((HomologicalComplex.eval AddCommGrpCat.{u + 1}
      c p).mapHomologicalComplex c).map ((D.mapHomologicalComplex c).map I.ι)) := by
    intro p
    apply siteCechDegreewise_quasiIso_of_coordinates X V.obj p I.ι
    intro t
    obtain ⟨Y, ⟨e⟩, -, hY⟩ := hAcyclic V hV p t
    exact siteCechOverAcyclic_withTerminal_sections_quasiIso X Y _ e G I hY
  have hrows : ∀ p : ℕ, QuasiIso (B.flip.rowCoaugmentation η hη p) := by
    intro p
    let P : Sheaf (J X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
      D ⋙ HomologicalComplex.eval AddCommGrpCat.{u + 1} c p
    haveI hP : QuasiIso ((P.mapHomologicalComplex c).map I.ι) := hdeg p
    have hrow : B.flip.rowCoaugmentation η hη p =
        (HomologicalComplex.singleMapHomologicalComplex P c 0).inv.app G ≫
          (P.mapHomologicalComplex c).map I.ι := by
      apply HomologicalComplex.from_single_hom_ext
      rw [HomologicalComplex₂.rowCoaugmentation_f_zero, HomologicalComplex.comp_f,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        Functor.mapHomologicalComplex_map_f]
      simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, η, P]
    rw [hrow]
    infer_instance
  let aug := siteCechTotalAugmentations V.obj hV.1 G I
  have hb : QuasiIso aug.choose_spec.choose :=
    siteCechBeta_quasiIso_of_rows aug.choose_spec.choose_spec.2.1 hrows
  have hcan := HodgeAtoms.siteCechToSheafCohomology_canonical.{0} V.obj hV.1 G n
  rw [show AddCommGrpCat.ofHom (siteCechToSheafCohomology.{u + 1, 0} V.obj hV.1
      (underlying.obj F) n) = _ from hcan]
  haveI := aug.choose_spec.choose_spec.2.2
  infer_instance

end HodgeAtoms.Stack
