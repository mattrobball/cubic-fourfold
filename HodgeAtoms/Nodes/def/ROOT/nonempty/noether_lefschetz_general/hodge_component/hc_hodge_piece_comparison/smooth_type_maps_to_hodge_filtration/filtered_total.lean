module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import HodgeConjecture.Mathlib.Algebra.Homology.StupidTruncation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import TauCeti.Algebra.Homology.Embedding.Extend

public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape (embeddingUpNatAdd embeddingUpNatAdd_f embeddingUpNat embeddingUpIntGE)
open HomologicalComplex HomologicalComplex₂

noncomputable section

namespace HodgeAtoms

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

local notation "Up" => ComplexShape.up ℕ
local notation "Bi" => HomologicalComplex₂ C Up Up

/-- Restriction to inner degrees at least the cutoff, reindexed from zero. This abbreviation
keeps the underlying restriction available for the total-complex summand maps. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.filtered_total.0.HodgeAtoms.rowsGE"]
abbrev rowsGE (K : Bi) (cutoff : ℕ) : Bi :=
  (((embeddingUpNatAdd cutoff).restrictionFunctor C).mapHomologicalComplex Up).obj K

private lemma shiftedSummandDegree (cutoff b j n : ℕ) :
    (ComplexShape.π Up Up Up (b, (embeddingUpNatAdd cutoff).f j) =
      (embeddingUpNatAdd cutoff).f n) ↔ ComplexShape.π Up Up Up (b, j) = n := by
  simp only [embeddingUpNatAdd_f]
  change b + (j + cutoff) = n + cutoff ↔ b + j = n
  omega

/-- Restricting along an embedding that is the identity on indices gives back the complex. -/
private def restrictionIsoId {X : CochainComplex C ℕ} {e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ)} [e.IsRelIff]
    (h : ∀ i, e.f i = i) : X.restriction e ≅ X :=
  Hom.isoOfComponents (fun i => X.XIsoOfEq (h i)) fun i j _ => by
    rw [restriction_d, XIsoOfEq_hom_comp_d, d_comp_XIsoOfEq_hom]

/-- Restricting twice agrees with restricting along the composite index function. -/
private def restrictionCompIsoOfFEq {X : CochainComplex C ℕ} {e e' e'' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ)}
    [e.IsRelIff] [e'.IsRelIff] [e''.IsRelIff] (h : ∀ i, e.f (e'.f i) = e''.f i) :
    (X.restriction e).restriction e' ≅ X.restriction e'' :=
  Hom.isoOfComponents (fun i => X.XIsoOfEq (h i)) fun i j _ => by
    rw [restriction_d, restriction_d, XIsoOfEq_hom_comp_d, restriction_d,
      d_comp_XIsoOfEq_hom]

/-- Retaining inner degrees `≥ 0` is the identity, through `XIsoOfEq` at each inner index. -/
private def rowsGEZeroIso (K : Bi) : rowsGE K 0 ≅ K :=
  Hom.isoOfComponents
    (fun p => restrictionIsoId (X := K.X p) (e := embeddingUpNatAdd 0)
      fun i => by simp [embeddingUpNatAdd_f]) fun p p' _ => by
    apply HomologicalComplex.hom_ext
    intro q
    simp only [restrictionIsoId, HomologicalComplex.comp_f, Hom.isoOfComponents_hom_f]
    show ((K.X p).XIsoOfEq
          (show (embeddingUpNatAdd 0).f q = q by simp [embeddingUpNatAdd_f])).hom ≫
        (K.d p p').f q =
      (K.d p p').f ((embeddingUpNatAdd 0).f q) ≫
        ((K.X p').XIsoOfEq
          (show (embeddingUpNatAdd 0).f q = q by simp [embeddingUpNatAdd_f])).hom
    exact (XIsoOfEq_hom_naturality _ _).symm

/-- Retaining inner degrees `≥ c + 1` is retaining degrees `≥ 1` of the bicomplex retained
above `c`, through `XIsoOfEq` at each inner index. -/
private def rowsSuccRowsGEIso (K : Bi) (c : ℕ) :
    rowsGE K (c + 1) ≅ rowsSuccUp (rowsGE K c) :=
  Hom.isoOfComponents
    (fun p => Hom.isoOfComponents
      (fun q => (K.X p).XIsoOfEq
        (show (embeddingUpNatAdd (c + 1)).f q = (embeddingUpNatAdd c).f (q + 1) by
          simp only [embeddingUpNatAdd_f]; omega)) fun q q' _ => by
        show ((K.X p).XIsoOfEq
            (show (embeddingUpNatAdd (c + 1)).f q = (embeddingUpNatAdd c).f (q + 1) by
              simp only [embeddingUpNatAdd_f]; omega)).hom ≫
          (K.X p).d ((embeddingUpNatAdd c).f (q + 1)) ((embeddingUpNatAdd c).f (q' + 1)) =
        (K.X p).d ((embeddingUpNatAdd (c + 1)).f q) ((embeddingUpNatAdd (c + 1)).f q') ≫
          ((K.X p).XIsoOfEq
            (show (embeddingUpNatAdd (c + 1)).f q' = (embeddingUpNatAdd c).f (q' + 1) by
              simp only [embeddingUpNatAdd_f]; omega)).hom
        rw [XIsoOfEq_hom_comp_d, d_comp_XIsoOfEq_hom])
    fun p p' _ => by
      apply HomologicalComplex.hom_ext
      intro q
      simp only [HomologicalComplex.comp_f, Hom.isoOfComponents_hom_f]
      show ((K.X p).XIsoOfEq
          (show (embeddingUpNatAdd (c + 1)).f q = (embeddingUpNatAdd c).f (q + 1) by
            simp only [embeddingUpNatAdd_f]; omega)).hom ≫
        (K.d p p').f ((embeddingUpNatAdd c).f (q + 1)) =
      (K.d p p').f ((embeddingUpNatAdd (c + 1)).f q) ≫
        ((K.X p').XIsoOfEq
          (show (embeddingUpNatAdd (c + 1)).f q = (embeddingUpNatAdd c).f (q + 1) by
            simp only [embeddingUpNatAdd_f]; omega)).hom
      exact (XIsoOfEq_hom_naturality _ _).symm

/-- The one-step inclusion of the total of the rows `≥ 1` into the restriction of the total
along `embeddingUpNatAdd 1`: restrict TauCeti's `rowsSuccUpι` and undo the extension. -/
private def totalStepMap (L : Bi) :
    (rowsSuccUp L).total Up ⟶ (L.total Up).restriction (embeddingUpNatAdd 1) :=
  (ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso C
      (embeddingUpNatAdd 1)).inv.app ((rowsSuccUp L).total Up) ≫
    HomologicalComplex.restrictionMap (rowsSuccUpι L) (embeddingUpNatAdd 1)

@[reassoc]
private lemma ιTotal_totalStepMap (L : Bi) (b j n : ℕ) (h) :
    (rowsSuccUp L).ιTotal Up b j n h ≫ (totalStepMap L).f n =
      L.ιTotal Up b (j + 1) ((embeddingUpNatAdd 1).f n)
        (by
          have hb : b + j = n := h
          simp only [embeddingUpNatAdd_f]
          change b + (j + 1) = n + 1
          omega) := by
  rw [totalStepMap, HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f]
  simp only [ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso_inv_app_f]
  have key : ∀ (m : ℕ) (hm : (embeddingUpNatAdd 1).f n = m)
      (hm' : ComplexShape.π Up Up Up (b, j + 1) = m),
      (rowsSuccUp L).ιTotal Up b j n h ≫
          (((rowsSuccUp L).total Up).extendXIso (embeddingUpNatAdd 1) hm).inv ≫
            (rowsSuccUpι L).f m =
        L.ιTotal Up b (j + 1) m hm' :=
    fun m hm hm' => by
      rw [embeddingUpNatAdd_f] at hm
      subst hm
      exact ιTotal_rowsSuccUpι_f L b j n h
  exact key _ rfl _

/-- Casting a summand inclusion by `XIsoOfEq` at its source object and at the total degree
on the right gives the summand inclusion at the cast indices. -/
private lemma XIsoOfEq_hom_ιTotal_comp_hom (K : Bi) {b j j' n n' : ℕ} (hj : j = j')
    (hn : n' = n) (h : ComplexShape.π Up Up Up (b, j') = n')
    (h' : ComplexShape.π Up Up Up (b, j) = n) :
    ((K.X b).XIsoOfEq hj).hom ≫ K.ιTotal Up b j' n' h ≫
        ((K.total Up).XIsoOfEq hn).hom =
      K.ιTotal Up b j n h' := by
  subst hj; subst hn; simp [HomologicalComplex.XIsoOfEq_rfl]

/-- Casting a summand inclusion by `XIsoOfEq` at its source object and by the inverse of
`XIsoOfEq` at the total degree on the right gives the summand inclusion at the cast indices. -/
private lemma XIsoOfEq_hom_ιTotal_comp_inv (K : Bi) {b j j' n n' : ℕ} (hj : j = j')
    (hn : n' = n) (h : ComplexShape.π Up Up Up (b, j') = n)
    (h' : ComplexShape.π Up Up Up (b, j) = n') :
    ((K.X b).XIsoOfEq hj).hom ≫ K.ιTotal Up b j' n h ≫
        ((K.total Up).XIsoOfEq hn).inv =
      K.ιTotal Up b j n' h' := by
  subst hj; subst hn; simp [HomologicalComplex.XIsoOfEq_rfl]

/-- The summand inclusion into the restriction of the untruncated total, built from the
identity at cutoff zero and the one-step inclusions on successive row restrictions. -/
private def totalInclusionNat (K : Bi) : ∀ cutoff : ℕ,
    (rowsGE K cutoff).total Up ⟶ (K.total Up).restriction (embeddingUpNatAdd cutoff)
  | 0 => HomologicalComplex₂.total.map (rowsGEZeroIso K).hom Up ≫
      (restrictionIsoId (X := K.total Up) (e := embeddingUpNatAdd 0)
        fun i => by simp [embeddingUpNatAdd_f]).inv
  | c + 1 => HomologicalComplex₂.total.map (rowsSuccRowsGEIso K c).hom Up ≫
      totalStepMap (rowsGE K c) ≫
      HomologicalComplex.restrictionMap (totalInclusionNat K c) (embeddingUpNatAdd 1) ≫
      (restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
        (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
        fun i => by simp only [embeddingUpNatAdd_f]; omega).hom

private lemma totalInclusionNat_zero (K : Bi) :
    totalInclusionNat K 0 = HomologicalComplex₂.total.map (rowsGEZeroIso K).hom Up ≫
      (restrictionIsoId (X := K.total Up) (e := embeddingUpNatAdd 0)
        fun i => by simp [embeddingUpNatAdd_f]).inv := rfl

private lemma totalInclusionNat_succ (K : Bi) (c : ℕ) :
    totalInclusionNat K (c + 1) =
      HomologicalComplex₂.total.map (rowsSuccRowsGEIso K c).hom Up ≫
      totalStepMap (rowsGE K c) ≫
      HomologicalComplex.restrictionMap (totalInclusionNat K c) (embeddingUpNatAdd 1) ≫
      (restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
        (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
        fun i => by simp only [embeddingUpNatAdd_f]; omega).hom := rfl

/-- The component in degree `n` of the summand inclusion into the retained total. -/
private def totalInclusionX (K : Bi) (cutoff n : ℕ) :
    ((rowsGE K cutoff).total Up).X n ⟶ (K.total Up).X ((embeddingUpNatAdd cutoff).f n) :=
  (totalInclusionNat K cutoff).f n

@[reassoc]
private lemma ιTotal_totalInclusionX (K : Bi) (cutoff b j n : ℕ) (h) :
    (rowsGE K cutoff).ιTotal Up b j n h ≫ totalInclusionX K cutoff n =
      K.ιTotal Up b ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f n)
        ((shiftedSummandDegree cutoff b j n).2 h) := by
  induction cutoff generalizing b j n with
  | zero =>
    simp only [totalInclusionX, totalInclusionNat_zero, HomologicalComplex.comp_f,
      ιTotal_map_assoc, rowsGEZeroIso, restrictionIsoId,
      Hom.isoOfComponents_hom_f, Hom.isoOfComponents_inv_f]
    exact XIsoOfEq_hom_ιTotal_comp_inv K _ _ _ _
  | succ c ih =>
    have hsucc : b + (j + 1) = n + 1 := by
      have hb : b + j = n := h
      omega
    have hih := ih b (j + 1) ((embeddingUpNatAdd 1).f n) (by
      simp only [embeddingUpNatAdd_f]
      change b + (j + 1) = n + 1
      exact hsucc)
    calc (rowsGE K (c + 1)).ιTotal Up b j n h ≫ totalInclusionX K (c + 1) n
        = (rowsGE K (c + 1)).ιTotal Up b j n h ≫
            (HomologicalComplex₂.total.map (rowsSuccRowsGEIso K c).hom Up).f n ≫
            (totalStepMap (rowsGE K c)).f n ≫
            totalInclusionX K c ((embeddingUpNatAdd 1).f n) ≫
            ((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
              (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
              fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n := by
          simp only [totalInclusionX, totalInclusionNat_succ, HomologicalComplex.comp_f,
            HomologicalComplex.restrictionMap_f]
      _ = ((rowsSuccRowsGEIso K c).hom.f b).f j ≫
            (rowsSuccUp (rowsGE K c)).ιTotal Up b j n h ≫
            (totalStepMap (rowsGE K c)).f n ≫
            totalInclusionX K c ((embeddingUpNatAdd 1).f n) ≫
            ((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
              (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
              fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n := by
          rw [ιTotal_map_assoc]
      _ = ((rowsSuccRowsGEIso K c).hom.f b).f j ≫
            (rowsGE K c).ιTotal Up b (j + 1) ((embeddingUpNatAdd 1).f n) (by
              simp only [embeddingUpNatAdd_f]
              change b + (j + 1) = n + 1
              exact hsucc) ≫
            totalInclusionX K c ((embeddingUpNatAdd 1).f n) ≫
            ((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
              (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
              fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n := by
          rw [ιTotal_totalStepMap_assoc]
      _ = ((rowsSuccRowsGEIso K c).hom.f b).f j ≫
            (((rowsGE K c).ιTotal Up b (j + 1) ((embeddingUpNatAdd 1).f n) (by
              simp only [embeddingUpNatAdd_f]
              change b + (j + 1) = n + 1
              exact hsucc)) ≫
              totalInclusionX K c ((embeddingUpNatAdd 1).f n)) ≫
              ((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
                (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
                fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n := by
          rw [← Category.assoc ((rowsGE K c).ιTotal Up b (j + 1)
              ((embeddingUpNatAdd 1).f n) _) (totalInclusionX K c ((embeddingUpNatAdd 1).f n))
            (((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
              (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
              fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n)]
      _ = ((rowsSuccRowsGEIso K c).hom.f b).f j ≫
            K.ιTotal Up b ((embeddingUpNatAdd c).f (j + 1))
              ((embeddingUpNatAdd c).f ((embeddingUpNatAdd 1).f n))
              ((shiftedSummandDegree c b (j + 1) ((embeddingUpNatAdd 1).f n)).2 (by
                simp only [embeddingUpNatAdd_f]
                change b + (j + 1) = n + 1
                exact hsucc)) ≫
              ((restrictionCompIsoOfFEq (X := K.total Up) (e := embeddingUpNatAdd c)
                (e' := embeddingUpNatAdd 1) (e'' := embeddingUpNatAdd (c + 1))
                fun i => by simp only [embeddingUpNatAdd_f]; omega).hom).f n := by
          rw [hih]
      _ = K.ιTotal Up b ((embeddingUpNatAdd (c + 1)).f j)
            ((embeddingUpNatAdd (c + 1)).f n)
            ((shiftedSummandDegree (c + 1) b j n).2 h) := by
          simp only [rowsSuccRowsGEIso, restrictionCompIsoOfFEq,
            Hom.isoOfComponents_hom_f]
          exact XIsoOfEq_hom_ιTotal_comp_hom K _ _ _ _

private lemma ιTotalOrZero_totalInclusionX (K : Bi) (cutoff b j n : ℕ) :
    (rowsGE K cutoff).ιTotalOrZero Up b j n ≫ totalInclusionX K cutoff n =
      K.ιTotalOrZero Up b ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f n) := by
  by_cases h : ComplexShape.π Up Up Up (b, j) = n
  · rw [(rowsGE K cutoff).ιTotalOrZero_eq Up b j n h, ιTotal_totalInclusionX,
      K.ιTotalOrZero_eq Up _ _ _ ((shiftedSummandDegree cutoff b j n).2 h)]
  · rw [(rowsGE K cutoff).ιTotalOrZero_eq_zero Up b j n h, zero_comp,
      K.ιTotalOrZero_eq_zero Up _ _ _ (fun hs => h ((shiftedSummandDegree cutoff b j n).1 hs))]

private lemma d₁_totalInclusionX (K : Bi) (cutoff b j n : ℕ) :
    (rowsGE K cutoff).d₁ Up b j n ≫ totalInclusionX K cutoff n =
      K.d₁ Up b ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f n) := by
  rw [d₁_eq' _ _ (ComplexShape.up_mk b (b + 1) rfl),
    d₁_eq' K _ (ComplexShape.up_mk b (b + 1) rfl), Linear.units_smul_comp,
    Category.assoc, ιTotalOrZero_totalInclusionX]
  rfl

private lemma d₂_totalInclusionX (K : Bi) (cutoff b j n : ℕ) :
    (rowsGE K cutoff).d₂ Up b j n ≫ totalInclusionX K cutoff n =
      K.d₂ Up b ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f n) := by
  rw [d₂_eq' _ _ _ (ComplexShape.up_mk j (j + 1) rfl),
    d₂_eq' K _ _ (ComplexShape.up_mk
      ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f (j + 1))
      (by simp only [embeddingUpNatAdd_f]; omega)),
    Linear.units_smul_comp, Category.assoc, ιTotalOrZero_totalInclusionX]
  rfl

private abbrev restrictedAugmentation (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (cutoff : ℕ) :
    E.restriction (embeddingUpNatAdd cutoff) ⟶ (rowsGE K cutoff).X 0 :=
  HomologicalComplex.restrictionMap η (embeddingUpNatAdd cutoff)

private lemma restrictedAugmentation_zero (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ) :
    restrictedAugmentation (C := C) K η cutoff ≫ (rowsGE K cutoff).d 0 1 = 0 := by
  change ((embeddingUpNatAdd cutoff).restrictionFunctor C).map η ≫
    ((embeddingUpNatAdd cutoff).restrictionFunctor C).map (K.d 0 1) = 0
  rw [← Functor.map_comp, hη, Functor.map_zero]

/-- Total coaugmentation from the same holomorphic morphism in retained degrees. -/
private def filteredCoaugmentationNat (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ) :
    E.restriction (embeddingUpNatAdd cutoff) ⟶ (rowsGE K cutoff).total Up :=
  (rowsGE K cutoff).totalCoaugmentation (restrictedAugmentation K η cutoff)
    (restrictedAugmentation_zero K η hη cutoff)

private lemma filteredRow_eq (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff j : ℕ) :
    (rowsGE K cutoff).rowCoaugmentation (restrictedAugmentation K η cutoff)
        (restrictedAugmentation_zero K η hη cutoff) j =
      K.rowCoaugmentation η hη ((embeddingUpNatAdd cutoff).f j) := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex₂.rowCoaugmentation_f_zero, restrictedAugmentation,
    HomologicalComplex.restrictionMap_f]

private theorem filteredCoaugmentationNat_quasiIso (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ)
    (hRows : ∀ j : ℕ, QuasiIso (HomologicalComplex₂.rowCoaugmentation (C := C) K η hη j)) :
    QuasiIso (filteredCoaugmentationNat K η hη cutoff) := by
  apply (rowsGE K cutoff).quasiIso_totalCoaugmentation
  intro j
  rw [filteredRow_eq]
  exact hRows ((embeddingUpNatAdd cutoff).f j)

private theorem filteredCoaugmentationNat_comp_inclusion (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ) :
    filteredCoaugmentationNat K η hη cutoff ≫ totalInclusionNat K cutoff =
      HomologicalComplex.restrictionMap
        (K.totalCoaugmentation η hη) (embeddingUpNatAdd cutoff) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f]
  change ((rowsGE K cutoff).totalCoaugmentation (restrictedAugmentation K η cutoff)
      (restrictedAugmentation_zero K η hη cutoff)).f n ≫ totalInclusionX K cutoff n =
      (K.totalCoaugmentation η hη).f ((embeddingUpNatAdd cutoff).f n)
  rw [HomologicalComplex₂.totalCoaugmentation_f, HomologicalComplex₂.totalCoaugmentation_f,
    Category.assoc, ιTotal_totalInclusionX]
  rfl

/-- The integer-sheaf truncation keeps exactly the same indices as shifting the
nonnegative complex before extension. -/
private lemma shiftedDegree (cutoff n : ℕ) :
    embeddingUpNat.f ((embeddingUpNatAdd cutoff).f n) = (embeddingUpIntGE (cutoff : ℤ)).f n := by
  simp only [ComplexShape.embeddingUpNat_f, embeddingUpNatAdd_f,
    ComplexShape.embeddingUpIntGE_f, Nat.cast_add, add_comm]

private def shiftedRestrictionIso (E : CochainComplex C ℕ) (cutoff : ℕ) :
    (E.extend embeddingUpNat).restriction (embeddingUpIntGE (cutoff : ℤ)) ≅
      E.restriction (embeddingUpNatAdd cutoff) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => E.extendXIso embeddingUpNat (shiftedDegree cutoff n)) ?_
  intro n m _
  change (E.extendXIso embeddingUpNat (shiftedDegree cutoff n)).hom ≫
      E.d ((embeddingUpNatAdd cutoff).f n) ((embeddingUpNatAdd cutoff).f m) =
    (E.extend embeddingUpNat).d ((embeddingUpIntGE (cutoff : ℤ)).f n)
      ((embeddingUpIntGE (cutoff : ℤ)).f m) ≫
        (E.extendXIso embeddingUpNat (shiftedDegree cutoff m)).hom
  rw [HomologicalComplex.extend_d_eq E embeddingUpNat
    (shiftedDegree cutoff n) (shiftedDegree cutoff m)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma shiftedRestrictionIso_naturality {E A : CochainComplex C ℕ}
    (f : E ⟶ A) (cutoff : ℕ) :
    HomologicalComplex.restrictionMap (HomologicalComplex.extendMap f embeddingUpNat)
        (embeddingUpIntGE (cutoff : ℤ)) ≫ (shiftedRestrictionIso A cutoff).hom =
      (shiftedRestrictionIso E cutoff).hom ≫
        HomologicalComplex.restrictionMap f (embeddingUpNatAdd cutoff) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  change
    (HomologicalComplex.extendMap f embeddingUpNat).f ((embeddingUpIntGE (cutoff : ℤ)).f n) ≫
        (A.extendXIso embeddingUpNat (shiftedDegree cutoff n)).hom =
      (E.extendXIso embeddingUpNat (shiftedDegree cutoff n)).hom ≫
        f.f ((embeddingUpNatAdd cutoff).f n)
  rw [HomologicalComplex.extendMap_f f embeddingUpNat (shiftedDegree cutoff n)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The full total complex, written as an integer-indexed extension so the degreewise
extension isomorphisms remain directly applicable. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.filtered_total.0.HodgeAtoms.totalInt"]
abbrev totalInt (K : HomologicalComplex₂ C Up Up) : CochainComplex C ℤ :=
  (K.total Up).extend embeddingUpNat

/-- The retained total complex, extended to integer degrees starting at the cutoff. The
abbreviation keeps the extension isomorphisms directly applicable. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.filtered_total.0.HodgeAtoms.filteredTotalInt"]
abbrev filteredTotalInt (K : HomologicalComplex₂ C Up Up) (cutoff : ℕ) : CochainComplex C ℤ :=
  ((rowsGE K cutoff).total Up).extend (embeddingUpIntGE (cutoff : ℤ))

/-- This is the ℤ extension of the summand inclusion, followed by the usual inclusion of
the degreewise restriction of the target. -/
private def totalInclusionInt (K : HomologicalComplex₂ C Up Up) (cutoff : ℕ) :
    filteredTotalInt (C := C) K cutoff ⟶ totalInt (C := C) K :=
  let e := embeddingUpIntGE (cutoff : ℤ)
  HomologicalComplex.extendMap
    (totalInclusionNat K cutoff ≫ (shiftedRestrictionIso (K.total Up) cutoff).inv) e ≫
      HomologicalComplex.stupidTruncInclusion (totalInt K) e

/-- The total coaugmentation extended to integer degrees. The abbreviation identifies its
source and target with the integer extensions used in the comparison square. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.filtered_total.0.HodgeAtoms.totalCoaugmentationInt"]
abbrev totalCoaugmentationInt (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) :
    E.extend embeddingUpNat ⟶ totalInt K :=
  HomologicalComplex.extendMap (K.totalCoaugmentation η hη) embeddingUpNat

/-- The source is the actual stupid truncation of the integer-indexed holomorphic complex. -/
private def filteredCoaugmentationInt (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ) :
    (E.extend embeddingUpNat).stupidTrunc (embeddingUpIntGE (cutoff : ℤ)) ⟶
      filteredTotalInt K cutoff :=
  HomologicalComplex.extendMap
    ((shiftedRestrictionIso E cutoff).hom ≫ filteredCoaugmentationNat K η hη cutoff)
    (embeddingUpIntGE (cutoff : ℤ))

private theorem totalCoaugmentationInt_quasiIso (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
    (hRows : ∀ j : ℕ, QuasiIso (HomologicalComplex₂.rowCoaugmentation (C := C) K η hη j)) :
    QuasiIso (totalCoaugmentationInt K η hη) :=
  (HomologicalComplex.quasiIso_extendMap_iff (K.totalCoaugmentation η hη) embeddingUpNat).2
    (K.quasiIso_totalCoaugmentation η hη hRows)

private theorem filteredCoaugmentationInt_quasiIso (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ)
    (hRows : ∀ j : ℕ, QuasiIso (HomologicalComplex₂.rowCoaugmentation (C := C) K η hη j)) :
    QuasiIso (filteredCoaugmentationInt K η hη cutoff) := by
  let := filteredCoaugmentationNat_quasiIso K η hη cutoff hRows
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).2
    (inferInstanceAs (QuasiIso
      ((shiftedRestrictionIso E cutoff).hom ≫ filteredCoaugmentationNat K η hη cutoff)))

private theorem filteredCoaugmentationInt_comp_inclusion (K : HomologicalComplex₂ C Up Up)
    {E : CochainComplex C ℕ} (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0) (cutoff : ℕ) :
    filteredCoaugmentationInt K η hη cutoff ≫ totalInclusionInt K cutoff =
      HomologicalComplex.stupidTruncInclusion
        (E.extend embeddingUpNat) (embeddingUpIntGE (cutoff : ℤ)) ≫
      totalCoaugmentationInt K η hη := by
  let e := embeddingUpIntGE (cutoff : ℤ)
  let eNat := embeddingUpNatAdd cutoff
  let u := K.totalCoaugmentation η hη
  let v := filteredCoaugmentationNat K η hη cutoff
  let i := totalInclusionNat K cutoff
  let eSrc := shiftedRestrictionIso E cutoff
  let eTgt := shiftedRestrictionIso (K.total Up) cutoff
  have hCore : eSrc.hom ≫ v ≫ i ≫ eTgt.inv =
      HomologicalComplex.restrictionMap (totalCoaugmentationInt K η hη) e := by
    calc
      _ = eSrc.hom ≫ (v ≫ i) ≫ eTgt.inv := by simp only [Category.assoc]
      _ = (eSrc.hom ≫ HomologicalComplex.restrictionMap u eNat) ≫ eTgt.inv := by
        rw [filteredCoaugmentationNat_comp_inclusion, Category.assoc]
      _ = (HomologicalComplex.restrictionMap (totalCoaugmentationInt K η hη) e ≫
          eTgt.hom) ≫ eTgt.inv :=
        congrArg
          (fun f : (E.extend embeddingUpNat).restriction e ⟶ (K.total Up).restriction eNat =>
            f ≫ eTgt.inv)
          (shiftedRestrictionIso_naturality u cutoff).symm
      _ = _ := by simp
  calc
    _ = HomologicalComplex.extendMap (eSrc.hom ≫ v ≫ i ≫ eTgt.inv) e ≫
          HomologicalComplex.stupidTruncInclusion (totalInt K) e := by
      simp only [filteredCoaugmentationInt, totalInclusionInt, HomologicalComplex.extendMap_comp,
        Category.assoc, e, v, i, eSrc, eTgt]
    _ = HomologicalComplex.stupidTruncMap (totalCoaugmentationInt K η hη) e ≫
          HomologicalComplex.stupidTruncInclusion (totalInt K) e := by
      rw [hCore]
      rfl
    _ = _ := HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion e
      (totalCoaugmentationInt K η hη)

/-- Restricting the inner degree of a coaugmented first-quadrant bicomplex commutes
with total coaugmentation and preserves its columnwise quasi-isomorphisms. -/
@[blueprint "coaugmented_bicomplex_filtered_total"]
theorem coaugmentedBicomplexFilteredTotal (K : Bi) {E : CochainComplex C ℕ}
    (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
    (hRows : ∀ j, QuasiIso (K.rowCoaugmentation η hη j)) (cutoff : ℕ) :
    let e := embeddingUpIntGE (cutoff : ℤ)
    let eNat := embeddingUpNatAdd cutoff
    let L : Bi := ((eNat.restrictionFunctor C).mapHomologicalComplex Up).obj K
    let ηL : E.restriction eNat ⟶ L.X 0 := restrictionMap η eNat
    let A := (K.total Up).extend embeddingUpNat
    let F := (L.total Up).extend e
    let EI := E.extend embeddingUpNat
    let u := extendMap (K.totalCoaugmentation η hη) embeddingUpNat
    ∃ (hηL : ηL ≫ L.d 0 1 = 0)
      (v : EI.stupidTrunc e ⟶ F) (i : F ⟶ A),
      QuasiIso u ∧ QuasiIso v ∧ EI.stupidTruncInclusion e ≫ u = v ≫ i ∧
      (∀ n (hn : embeddingUpNat.f (eNat.f n) = e.f n),
        (extendXIso (EI.restriction e) e (i := n) rfl).inv ≫
            v.f (e.f n) ≫ (extendXIso (L.total Up) e (i := n) rfl).hom =
          (E.extendXIso embeddingUpNat hn).hom ≫ (L.totalCoaugmentation ηL hηL).f n) ∧
      (∀ b j n (h : ComplexShape.π Up Up Up (b, j) = n)
        (hn : embeddingUpNat.f (eNat.f n) = e.f n),
        ∃ h' : ComplexShape.π Up Up Up (b, eNat.f j) = eNat.f n,
          L.ιTotal Up b j n h ≫ (extendXIso (L.total Up) e (i := n) rfl).inv ≫
              i.f (e.f n) ≫ ((K.total Up).extendXIso embeddingUpNat hn).hom =
            K.ιTotal Up b (eNat.f j) (eNat.f n) h') := by
  refine ⟨restrictedAugmentation_zero K η hη cutoff, filteredCoaugmentationInt K η hη cutoff,
    totalInclusionInt K cutoff, totalCoaugmentationInt_quasiIso K η hη hRows,
    filteredCoaugmentationInt_quasiIso K η hη cutoff hRows,
    (filteredCoaugmentationInt_comp_inclusion K η hη cutoff).symm, ?_, ?_⟩
  · intro n hn
    rw [filteredCoaugmentationInt, extendMap_f _ _ (i := n) rfl, comp_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    let j := ((rowsGE K cutoff).total Up).extendXIso (embeddingUpIntGE (cutoff : ℤ))
      (i := n) rfl
    change (shiftedRestrictionIso E cutoff).hom.f n ≫
      (filteredCoaugmentationNat K η hη cutoff).f n ≫ j.inv ≫ j.hom = _
    rw [Iso.inv_hom_id, Category.comp_id]
    rfl
  · intro b j n h hn
    refine ⟨(shiftedSummandDegree cutoff b j n).2 h, ?_⟩
    rw [totalInclusionInt, comp_f, extendMap_f _ _ (i := n) rfl, comp_f,
      stupidTruncInclusion_f _ _ (i := n) rfl, stupidTruncXIso_rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (rowsGE K cutoff).ιTotal Up b j n h ≫ totalInclusionX K cutoff n ≫
      (shiftedRestrictionIso (K.total Up) cutoff).inv.f n ≫
        (extendXIso (K.total Up) embeddingUpNat hn).hom =
      K.ιTotal Up b ((embeddingUpNatAdd cutoff).f j) ((embeddingUpNatAdd cutoff).f n) _
    have hInv : (shiftedRestrictionIso (K.total Up) cutoff).inv.f n =
        (extendXIso (K.total Up) embeddingUpNat hn).inv := rfl
    rw [hInv, Iso.inv_hom_id, Category.comp_id, ιTotal_totalInclusionX]

end HodgeAtoms
