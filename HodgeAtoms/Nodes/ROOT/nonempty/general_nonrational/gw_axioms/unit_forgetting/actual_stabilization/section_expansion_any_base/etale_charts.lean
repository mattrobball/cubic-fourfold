module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StacksFrontier.RingTheory.NodalChart.Basic
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Node.Flat
import StacksFrontier.AlgebraicGeometry.Curves.NodalChartNeighbourhoodOfNodal
import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleLocalStructure
import StacksFrontier.AlgebraicGeometry.Curves.NodalChartBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleSectionComplement
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful
import StacksFrontier.AlgebraicGeometry.Etale.UnramifiedTopological.Sections
import StacksFrontier.AlgebraicGeometry.Descent.InvariantOpenAlongFlatBaseChange
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The Stacks nodal chart ring `R[x,y]/(xy - h)` is isomorphic, as an `R`-algebra, to
TauCeti's sealed `NodeAlgebra R h`. -/
noncomputable def nodalChartRingEquivNodeAlgebra (R : Type u) [CommRing R] (h : R) :
    Stacks.nodalChartRing R h ≃ₐ[R] TauCeti.NodeAlgebra R h :=
  let f : Stacks.nodalChartRing R h →ₐ[R] TauCeti.NodeAlgebra R h :=
    Stacks.nodalLift (R := R) (h := h) (B := TauCeti.NodeAlgebra R h)
      ![TauCeti.NodeAlgebra.coord h 0, TauCeti.NodeAlgebra.coord h 1]
      (by
        rw [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact TauCeti.NodeAlgebra.coord_zero_mul_coord_one h)
  let g : TauCeti.NodeAlgebra R h →ₐ[R] Stacks.nodalChartRing R h :=
    TauCeti.NodeAlgebra.lift h (Stacks.nodalGen R h 0) (Stacks.nodalGen R h 1)
      (Stacks.nodalGen_zero_mul_nodalGen_one h)
  have hfg : f.comp g = AlgHom.id R (TauCeti.NodeAlgebra R h) := by
    apply TauCeti.NodeAlgebra.hom_ext h
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g,
        TauCeti.NodeAlgebra.lift_coord_zero, Stacks.nodalLift_nodalGen,
        Matrix.cons_val_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g,
        TauCeti.NodeAlgebra.lift_coord_one, Stacks.nodalLift_nodalGen,
        Matrix.cons_val_one, Matrix.cons_val_zero]
  have hgf : g.comp f = AlgHom.id R (Stacks.nodalChartRing R h) := by
    apply Stacks.nodalChartRing_algHom_ext (h := h)
    intro i
    fin_cases i
    · simp [f, g, Stacks.nodalLift_nodalGen]
    · simp [f, g, Stacks.nodalLift_nodalGen]
  AlgEquiv.ofAlgHom f g hfg hgf

/-- Over an arbitrary base, TauCeti's at-worst-nodal property of relative dimension one implies
the StacksFrontier notion. -/
theorem isAtWorstNodal_of_tauCeti {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f) :
    Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne f := by
  haveI : MorphismProperty.RespectsIso
      (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := @Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u})
    _ (AlgebraicGeometry.iSup_affineOpens_eq_top S)]
  intro U
  have hrest : TauCeti.AlgebraicGeometry.affineAtWorstNodalOfRelativeDimensionOne
      (f ∣_ U.val) :=
    HasAffineProperty.restrict
      (P := @TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.{u})
      (Q := TauCeti.AlgebraicGeometry.affineAtWorstNodalOfRelativeDimensionOne) hf U
  have hAff : TauCeti.AlgebraicGeometry.AffineAtWorstNodalOfRelativeDimensionOne
      ((f ∣_ U.val) ≫ (U.val : Scheme).isoSpec.hom) :=
    (TauCeti.AlgebraicGeometry.affineAtWorstNodalOfRelativeDimensionOne_iff_isoSpec
      (f ∣_ U.val)).mp hrest
  let e : (U.val : Scheme) ≅ Spec Γ((U.val : Scheme), ⊤) := (U.val : Scheme).isoSpec
  have htauF : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (f ∣_ U.val) :=
    (TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec
      (f ∣_ U.val) e).mpr (by simpa [e] using hAff)
  haveI : MorphismProperty.RespectsIso
      (@TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have htauComp : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      ((f ∣_ U.val) ≫ e.hom) :=
    (MorphismProperty.cancel_right_of_respectsIso
      (P := @TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.{u})
      (f ∣_ U.val) e.hom).mpr htauF
  have hStacksComp : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
      ((f ∣_ U.val) ≫ e.hom) :=
    (atWorstNodal_spec_iff ((f ∣_ U.val) ≫ e.hom)).mp htauComp
  exact (MorphismProperty.cancel_right_of_respectsIso
    (P := @Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u})
    (f ∣_ U.val) e.hom).mp hStacksComp

/-- A closed embedding identifies every open of its source with the preimage of an open of its
target. -/
theorem exists_open_preimage_eq_of_isClosedImmersion {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (W : X.Opens) :
    ∃ V : Y.Opens, i ⁻¹ᵁ V = W := by
  have hf := IsClosedImmersion.isClosedEmbedding i
  obtain ⟨W', hW'o, hW'⟩ := hf.isInducing.isOpen_iff.1 W.isOpen
  refine ⟨⟨W', hW'o⟩, ?_⟩
  ext x
  change x ∈ i.base ⁻¹' W' ↔ x ∈ W
  rw [hW']
  rfl

/-- The standard section of the nodal chart `Spec A[x,y]/(xy - ab)` at `(a, b)`. -/
noncomputable def nodeAlgebraSectionSpec (A : Type u) [CommRing A] (a b : A) :
    Spec (.of A) ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))) :=
  Spec.map (CommRingCat.ofHom
    (TauCeti.NodeAlgebra.lift (a * b) a b (by simp)).toRingHom)

/-- **Étale chart of a nodal family at a section, with the section lifted to a chart section.**
For `f : C ⟶ S` at worst nodal of relative dimension one, a closed section `δ : S ⟶ C`, and
a point `s` of `S`, there are an affine étale neighbourhood `Spec A ⟶ S` of `s`, elements
`a, b ∈ A`, and a scheme `U` with étale maps `U ⟶ C` and
`U ⟶ Spec A[x,y]/(xy - ab)` over `Spec A`, and a lift `lift : Spec A ⟶ U` of `δ` that lands
on the chart section `(a, b)`. Both squares with `lift` are cartesian: the preimage of `δ` in
`U` and the preimage of the chart section `(a, b)` agree as closed subschemes of `U`, and both
are identified with the lifted base. -/
theorem exists_etale_nodalChart_section {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (hδ_closed : IsClosedImmersion δ) (s : S) :
    ∃ (A : Type u) (_ : CommRing A) (base : Spec (.of A) ⟶ S)
      (_ : Etale base) (a b : A),
      s ∈ Set.range base.base ∧
      ∃ (U : Scheme.{u}) (toSource : U ⟶ C)
        (toChart : U ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))))
        (lift : Spec (.of A) ⟶ U),
        Etale toSource ∧ Etale toChart ∧
        toSource ≫ f =
          toChart ≫ Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A (a * b)))) ≫
            base ∧
        δ s ∈ Set.range toSource.base ∧
        lift ≫ toSource = base ≫ δ ∧
        IsPullback lift base toSource δ ∧
        IsPullback lift (𝟙 (Spec (.of A))) toChart (nodeAlgebraSectionSpec A a b) := by
  classical
  let hStacks : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne f :=
    isAtWorstNodal_of_tauCeti hf
  obtain ⟨d⟩ := Stacks.NodalEtaleLocalStructure.nonempty_nodalChartNeighbourhood_of_atWorstNodal
    f hStacks (δ s)
  let B := d.base
  let h0 := d.param
  let R0 := Stacks.nodalChartRing B h0
  let U0 := d.U
  let source0 : U0 ⟶ C := d.toSource
  let chart0 : U0 ⟶ Spec (.of R0) := d.toChart
  let base0 : Spec (.of B) ⟶ S := d.toBase
  haveI : Etale source0 := d.etale_toSource
  haveI : Etale chart0 := d.etale_toChart
  haveI : Etale base0 := d.etale_toBase
  let chart0ToB : Spec (.of R0) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B R0))
  let pU0 : U0 ⟶ Spec (.of B) := chart0 ≫ chart0ToB
  -- Lift the section to an étale neighbourhood of the base point.
  let W : Scheme.{u} := pullback source0 δ
  let wFst : W ⟶ U0 := pullback.fst source0 δ
  let wSnd : W ⟶ S := pullback.snd source0 δ
  have hWcomm : wFst ≫ source0 = wSnd ≫ δ := pullback.condition
  haveI : Etale wSnd := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback source0 δ) (inferInstance : Etale source0)
  let wToB : W ⟶ Spec (.of B) := wFst ≫ pU0
  have hwToB_base : wToB ≫ base0 = wSnd := by
    calc
      wToB ≫ base0 = wFst ≫ (chart0 ≫ chart0ToB ≫ base0) := by
        simp only [wToB, pU0, Category.assoc]
      _ = wFst ≫ (source0 ≫ f) := by rw [d.comm]
      _ = (wFst ≫ source0) ≫ f := by rw [Category.assoc]
      _ = (wSnd ≫ δ) ≫ f := by rw [hWcomm]
      _ = wSnd := by rw [Category.assoc, hδ, Category.comp_id]
  haveI : Etale wToB := by
    have hcomp : Etale (wToB ≫ base0) := by
      rw [hwToB_base]
      infer_instance
    exact Stacks.AlgebraicGeometry.Etale.of_comp_right wToB base0
  obtain ⟨pt, hpt⟩ := Scheme.Pullback.exists_preimage_pullback (f := source0) (g := δ)
    d.pt s d.pt_mem
  obtain ⟨_, ⟨T, hTaff, rfl⟩, hwT, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ pt) isOpen_univ
  let Tsch : Scheme.{u} := AlgebraicGeometry.Scheme.Opens.toScheme T
  haveI : IsAffine Tsch := hTaff
  let iT : Tsch ⟶ W := AlgebraicGeometry.Scheme.Opens.ι T
  haveI : Etale iT := inferInstance
  let TtoS : Tsch ⟶ S := iT ≫ wSnd
  let TtoBorig : Tsch ⟶ Spec (.of B) := iT ≫ wToB
  let TtoU0 : Tsch ⟶ U0 := iT ≫ wFst
  haveI : Etale TtoS := by
    dsimp [TtoS]
    infer_instance
  have hTtoS_eq : TtoS = TtoBorig ≫ base0 := by
    calc
      TtoS = iT ≫ wSnd := rfl
      _ = iT ≫ (wToB ≫ base0) := by rw [hwToB_base]
      _ = (iT ≫ wToB) ≫ base0 := by simp only [Category.assoc]
      _ = TtoBorig ≫ base0 := rfl
  let A : Type u := ToType (Γ(Tsch, ⊤))
  let eT : Tsch ≅ Spec (.of A) := Scheme.isoSpec Tsch
  let Tbase : Spec (.of A) ⟶ S := eT.inv ≫ TtoS
  haveI : Etale Tbase := by
    dsimp [Tbase]
    infer_instance
  let TtoU0A : Spec (.of A) ⟶ U0 := eT.inv ≫ TtoU0
  let TtoBA : Spec (.of A) ⟶ Spec (.of B) := eT.inv ≫ TtoBorig
  haveI : Etale TtoBA := by
    dsimp [TtoBA]
    infer_instance
  let φ : B →+* A := (Spec.preimage TtoBA).hom
  have hTtoBA_spec : Spec.map (CommRingCat.ofHom φ) = TtoBA := by
    simpa [φ] using Spec.map_preimage TtoBA
  let σ_chart : Spec (.of A) ⟶ Spec (.of R0) := TtoU0A ≫ chart0
  let ψ : R0 →+* A := (Spec.preimage σ_chart).hom
  have hcomp_chart : σ_chart ≫ chart0ToB = TtoBA := by
    simp only [σ_chart, chart0ToB, TtoU0A, TtoBA, TtoU0, TtoBorig, wToB, pU0,
      Category.assoc]
  have hψφ : ∀ x : B, ψ (algebraMap B R0 x) = φ x := by
    intro x
    have hpre := congrArg Spec.preimage hcomp_chart
    rw [Spec.preimage_comp] at hpre
    have hx := congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of A => f.hom x) hpre
    simpa [ψ, φ, chart0ToB] using hx
  let a : A := ψ (Stacks.nodalGen B h0 0)
  let b : A := ψ (Stacks.nodalGen B h0 1)
  have hmul : a * b = φ h0 := by
    calc
      a * b = ψ (Stacks.nodalGen B h0 0 * Stacks.nodalGen B h0 1) := by
        rw [map_mul]
      _ = ψ (algebraMap B R0 h0) := by rw [Stacks.nodalGen_zero_mul_nodalGen_one]
      _ = φ h0 := hψφ h0
  have hs_mem : s ∈ Set.range Tbase.base := by
    refine ⟨eT.hom ⟨pt, hwT⟩, ?_⟩
    change TtoS (eT.inv (eT.hom ⟨pt, hwT⟩)) = s
    have hinv : eT.inv (eT.hom ⟨pt, hwT⟩) = ⟨pt, hwT⟩ := by
      have h : (eT.hom ≫ eT.inv) ⟨pt, hwT⟩ = ⟨pt, hwT⟩ := by
        rw [eT.hom_inv_id]
        rfl
      exact (Scheme.Hom.comp_apply eT.hom eT.inv ⟨pt, hwT⟩).symm.trans h
    rw [hinv]
    change wSnd (iT ⟨pt, hwT⟩) = s
    rw [show iT ⟨pt, hwT⟩ = pt from rfl]
    exact hpt.2
  -- The chart over `Spec A` and the measured base change `U` of the original chart.
  let Ufinal : Scheme.{u} := pullback pU0 TtoBA
  let ufFst : Ufinal ⟶ U0 := pullback.fst pU0 TtoBA
  let ufSnd : Ufinal ⟶ Spec (.of A) := pullback.snd pU0 TtoBA
  have hufComm : ufFst ≫ pU0 = ufSnd ≫ TtoBA := pullback.condition
  haveI : Etale ufFst := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback pU0 TtoBA).flip (inferInstance : Etale TtoBA)
  let toSourceF : Ufinal ⟶ C := ufFst ≫ source0
  haveI : Etale toSourceF := by
    dsimp [toSourceF]
    infer_instance
  let liftU0 : Spec (.of A) ⟶ U0 := TtoU0A
  let liftU : Spec (.of A) ⟶ Ufinal :=
    pullback.lift liftU0 (𝟙 (Spec (.of A))) (by
      rw [Category.id_comp]
      simp only [liftU0, TtoU0A, TtoU0, TtoBA, TtoBorig, wToB, pU0,
        Category.assoc])
  have hlift_fst : liftU ≫ ufFst = liftU0 := pullback.lift_fst _ _ _
  have hlift_snd : liftU ≫ ufSnd = 𝟙 (Spec (.of A)) := pullback.lift_snd _ _ _
  have hlift_source : liftU ≫ toSourceF = Tbase ≫ δ := by
    rw [← Category.assoc, hlift_fst]
    change TtoU0A ≫ source0 = Tbase ≫ δ
    simp only [TtoU0A, TtoU0, Tbase, TtoS, iT, Category.assoc]
    rw [hWcomm]
  -- The Stacks chart over `Spec A`.
  let chartA : Scheme.{u} := Spec (.of (Stacks.nodalChartRing A (φ h0)))
  let chartAToA : chartA ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Stacks.nodalChartRing A (φ h0))))
  let chartATo0 : chartA ⟶ Spec (.of R0) :=
    Spec.map (CommRingCat.ofHom (Stacks.nodalChartMap φ h0))
  have hChartSq : IsPullback chartATo0 chartAToA chart0ToB TtoBA := by
    have h := Stacks.NodalEtaleLocalStructure.isPullback_specMap_nodalChartMap φ h0
    rw [hTtoBA_spec] at h
    simpa only [chartATo0, chartAToA, chart0ToB] using h
  haveI : Etale chartATo0 := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      hChartSq.flip (inferInstance : Etale TtoBA)
  let toChartA : Ufinal ⟶ chartA :=
    hChartSq.lift (ufFst ≫ chart0) ufSnd (by
      rw [Category.assoc]
      exact hufComm)
  have htoChartA_zero : toChartA ≫ chartATo0 = ufFst ≫ chart0 :=
    hChartSq.lift_fst _ _ _
  have htoChartA_base : toChartA ≫ chartAToA = ufSnd :=
    hChartSq.lift_snd _ _ _
  -- Transport the chart ring to TauCeti's `NodeAlgebra A (a * b)`.
  let fNode : Stacks.nodalChartRing A (φ h0) →+* TauCeti.NodeAlgebra A (a * b) :=
    Stacks.NodalEtaleLocalStructure.chartLift (h := φ h0)
      (algebraMap A (TauCeti.NodeAlgebra A (a * b)))
      ![TauCeti.NodeAlgebra.coord (a * b) 0, TauCeti.NodeAlgebra.coord (a * b) 1]
      (by
        simp [Matrix.cons_val_zero, Matrix.cons_val_one,
          TauCeti.NodeAlgebra.coord_zero_mul_coord_one, hmul.symm])
  let gNode : TauCeti.NodeAlgebra A (a * b) →+* Stacks.nodalChartRing A (φ h0) :=
    (TauCeti.NodeAlgebra.lift (a * b) (Stacks.nodalGen A (φ h0) 0)
      (Stacks.nodalGen A (φ h0) 1) (by
        rw [Stacks.nodalGen_zero_mul_nodalGen_one, hmul])).toRingHom
  let fNodeA : Stacks.nodalChartRing A (φ h0) →ₐ[A] TauCeti.NodeAlgebra A (a * b) :=
    { toRingHom := fNode
      commutes' := fun r => by
        dsimp [fNode]
        rw [Stacks.NodalEtaleLocalStructure.chartLift_algebraMap] }
  let gNodeA : TauCeti.NodeAlgebra A (a * b) →ₐ[A] Stacks.nodalChartRing A (φ h0) :=
    TauCeti.NodeAlgebra.lift (a * b) (Stacks.nodalGen A (φ h0) 0)
      (Stacks.nodalGen A (φ h0) 1) (by
        rw [Stacks.nodalGen_zero_mul_nodalGen_one, hmul])
  have hNode_gen (i : Fin 2) :
      fNode (Stacks.nodalGen A (φ h0) i) = TauCeti.NodeAlgebra.coord (a * b) i := by
    fin_cases i <;> simp [fNode]
  have hNode_fg : fNodeA.comp gNodeA = AlgHom.id A (TauCeti.NodeAlgebra A (a * b)) := by
    apply TauCeti.NodeAlgebra.hom_ext (a * b)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, fNodeA, gNodeA,
        TauCeti.NodeAlgebra.lift_coord_zero]
      exact hNode_gen 0
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, fNodeA, gNodeA,
        TauCeti.NodeAlgebra.lift_coord_one]
      exact hNode_gen 1
  have hNode_gf : gNodeA.comp fNodeA = AlgHom.id A (Stacks.nodalChartRing A (φ h0)) := by
    apply Stacks.nodalChartRing_algHom_ext (h := φ h0)
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show fNodeA (Stacks.nodalGen A (φ h0) i) = TauCeti.NodeAlgebra.coord (a * b) i from
      hNode_gen i]
    dsimp [gNodeA]
    rw [TauCeti.NodeAlgebra.lift_coord]
    fin_cases i <;> rfl
  let eNode : Stacks.nodalChartRing A (φ h0) ≃ₐ[A] TauCeti.NodeAlgebra A (a * b) :=
    AlgEquiv.ofAlgHom fNodeA gNodeA hNode_fg hNode_gf
  have heNode_symm_gen (i : Fin 2) :
      eNode.symm (TauCeti.NodeAlgebra.coord (a * b) i) =
        Stacks.nodalGen A (φ h0) i := by
    rw [← hNode_gen i]
    exact eNode.symm_apply_apply (Stacks.nodalGen A (φ h0) i)
  let chartAToNode : chartA ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))) :=
    Spec.map (CommRingCat.ofHom eNode.symm.toRingHom)
  haveI : Etale chartAToNode := by
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.Etale.of_bijective eNode.symm.bijective)
  let chartNodeToA : Spec (.of (TauCeti.NodeAlgebra A (a * b))) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A (a * b))))
  have hChartNodeToA : chartAToNode ≫ chartNodeToA = chartAToA := by
    change Spec.map (CommRingCat.ofHom eNode.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A (a * b)))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Stacks.nodalChartRing A (φ h0))))
    rw [← Spec.map_comp]
    congr 1
    ext x
    change eNode.symm (algebraMap A (TauCeti.NodeAlgebra A (a * b)) x) =
      algebraMap A (Stacks.nodalChartRing A (φ h0)) x
    exact eNode.symm.commutes x
  let toChart : Ufinal ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))) :=
    toChartA ≫ chartAToNode
  haveI : Etale toChartA := by
    have h1 : Etale (toChartA ≫ chartATo0) := by
      rw [htoChartA_zero]
      infer_instance
    exact Stacks.AlgebraicGeometry.Etale.of_comp_right toChartA chartATo0
  haveI : Etale toChart := by
    dsimp [toChart]
    infer_instance
  have htoChartNodeToA : toChart ≫ chartNodeToA = ufSnd := by
    calc
      toChart ≫ chartNodeToA = (toChartA ≫ chartAToNode) ≫ chartNodeToA := rfl
      _ = toChartA ≫ (chartAToNode ≫ chartNodeToA) := by rw [Category.assoc]
      _ = toChartA ≫ chartAToA := by rw [hChartNodeToA]
      _ = ufSnd := htoChartA_base
  have hTB : TtoBA ≫ base0 = Tbase := by
    dsimp [TtoBA, Tbase]
    rw [Category.assoc, ← hTtoS_eq]
  have hDcomm : source0 ≫ f = pU0 ≫ base0 := by
    simpa [pU0, chart0ToB] using d.comm
  have htoChart_comm : toSourceF ≫ f =
      toChart ≫ chartNodeToA ≫ Tbase := by
    rw [← Category.assoc, htoChartNodeToA]
    calc
      toSourceF ≫ f = (ufFst ≫ source0) ≫ f := rfl
      _ = ufFst ≫ (source0 ≫ f) := Category.assoc _ _ _
      _ = ufFst ≫ (pU0 ≫ base0) := by rw [hDcomm]
      _ = (ufFst ≫ pU0) ≫ base0 := (Category.assoc _ _ _).symm
      _ = (ufSnd ≫ TtoBA) ≫ base0 := by rw [hufComm]
      _ = ufSnd ≫ (TtoBA ≫ base0) := Category.assoc _ _ _
      _ = ufSnd ≫ Tbase := by rw [hTB]
  -- The section over `Spec A` in the chart.
  let secA : Spec (.of A) ⟶ chartA :=
    hChartSq.lift σ_chart (𝟙 (Spec (.of A))) (by
      rw [Category.id_comp]
      exact hcomp_chart)
  have hsecA_zero : secA ≫ chartATo0 = σ_chart := hChartSq.lift_fst _ _ _
  have hsecA_base : secA ≫ chartAToA = 𝟙 (Spec (.of A)) := hChartSq.lift_snd _ _ _
  have hlift_toChartA : liftU ≫ toChartA = secA := by
    apply hChartSq.hom_ext
    · calc
        (liftU ≫ toChartA) ≫ chartATo0 = liftU ≫ (toChartA ≫ chartATo0) := by
          rw [Category.assoc]
        _ = liftU ≫ (ufFst ≫ chart0) := by rw [htoChartA_zero]
        _ = (liftU ≫ ufFst) ≫ chart0 := by rw [Category.assoc]
        _ = liftU0 ≫ chart0 := by rw [hlift_fst]
        _ = TtoU0A ≫ chart0 := rfl
        _ = σ_chart := rfl
        _ = secA ≫ chartATo0 := hsecA_zero.symm
    · calc
        (liftU ≫ toChartA) ≫ chartAToA = liftU ≫ (toChartA ≫ chartAToA) := by
          rw [Category.assoc]
        _ = liftU ≫ ufSnd := by rw [htoChartA_base]
        _ = 𝟙 (Spec (.of A)) := hlift_snd
        _ = secA ≫ chartAToA := hsecA_base.symm
  let secF : Spec (.of A) ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))) :=
    liftU ≫ toChart
  have hsecF_eqA : secF = secA ≫ chartAToNode := by
    dsimp [secF, toChart]
    rw [← Category.assoc, hlift_toChartA]
  have hsecF_snd : secF ≫ chartNodeToA = 𝟙 (Spec (.of A)) := by
    dsimp [secF]
    rw [Category.assoc, htoChartNodeToA, hlift_snd]
  let ρsecA : Stacks.nodalChartRing A (φ h0) →+* A := (Spec.preimage secA).hom
  have hρsecA_alg : ∀ r : A,
      ρsecA (algebraMap A (Stacks.nodalChartRing A (φ h0)) r) = r := by
    intro r
    have hpre := congrArg Spec.preimage hsecA_base
    rw [Spec.preimage_comp, Spec.preimage_id] at hpre
    have h := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of A => f.hom r) hpre
    simpa [ρsecA, chartAToA] using h
  have hρsecA_gen (i : Fin 2) :
      ρsecA (Stacks.nodalGen A (φ h0) i) = ψ (Stacks.nodalGen B h0 i) := by
    have hpre := congrArg Spec.preimage hsecA_zero
    rw [Spec.preimage_comp] at hpre
    have h := congrArg (fun f : CommRingCat.of R0 ⟶ CommRingCat.of A => f.hom
      (Stacks.nodalGen B h0 i)) hpre
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    have hchartpre : (Spec.preimage chartATo0).hom = Stacks.nodalChartMap φ h0 := by
      dsimp [chartATo0]
      rw [Spec.preimage_map]
      rfl
    rw [hchartpre, Stacks.nodalChartMap_nodalGen] at h
    simpa [ρsecA, ψ] using h
  let ρF : TauCeti.NodeAlgebra A (a * b) →+* A := (Spec.preimage secF).hom
  have hρF_apply : ∀ x : TauCeti.NodeAlgebra A (a * b),
      ρF x = ρsecA (eNode.symm x) := by
    intro x
    have hpre := congrArg Spec.preimage hsecF_eqA
    rw [Spec.preimage_comp] at hpre
    have h := congrArg (fun f : CommRingCat.of (TauCeti.NodeAlgebra A (a * b)) ⟶
      CommRingCat.of A => f.hom x) hpre
    simpa [ρF, ρsecA, chartAToNode, eNode] using h
  have hρF_commutes : ∀ r : A,
      ρF (algebraMap A (TauCeti.NodeAlgebra A (a * b)) r) = r := by
    intro r
    rw [hρF_apply, eNode.symm.commutes r]
    exact hρsecA_alg r
  have hρF_coord0 : ρF (TauCeti.NodeAlgebra.coord (a * b) 0) = a := by
    rw [hρF_apply, heNode_symm_gen 0, hρsecA_gen 0]
  have hρF_coord1 : ρF (TauCeti.NodeAlgebra.coord (a * b) 1) = b := by
    rw [hρF_apply, heNode_symm_gen 1, hρsecA_gen 1]
  have hsec_eq : secF = nodeAlgebraSectionSpec A a b := by
    apply Spec.preimage_injective
    ext x
    have hleft : (Spec.preimage secF).hom x = ρF x := rfl
    have hright : (Spec.preimage (nodeAlgebraSectionSpec A a b)).hom x =
        (TauCeti.NodeAlgebra.lift (a * b) a b (by simp)).toRingHom x := by
      simp [nodeAlgebraSectionSpec]
    rw [hleft, hright]
    let ρFAlg : TauCeti.NodeAlgebra A (a * b) →ₐ[A] A :=
      { toRingHom := ρF, commutes' := hρF_commutes }
    let sectAlg : TauCeti.NodeAlgebra A (a * b) →ₐ[A] A :=
      TauCeti.NodeAlgebra.lift (a * b) a b (by simp)
    have hAlg : ρFAlg = sectAlg := by
      apply TauCeti.NodeAlgebra.hom_ext (a * b)
      · simp only [ρFAlg, sectAlg, TauCeti.NodeAlgebra.lift_coord_zero]
        exact hρF_coord0
      · simp only [ρFAlg, sectAlg, TauCeti.NodeAlgebra.lift_coord_one]
        exact hρF_coord1
    exact congrArg (fun f : TauCeti.NodeAlgebra A (a * b) →+* A => f x)
      (congrArg AlgHom.toRingHom hAlg)
  -- The alternative pullback presentation of the preimage of `δ`.
  let Palt : Scheme.{u} := pullback wToB TtoBA
  let paW : Palt ⟶ W := pullback.fst wToB TtoBA
  let paA : Palt ⟶ Spec (.of A) := pullback.snd wToB TtoBA
  have hPaltComm : paW ≫ wToB = paA ≫ TtoBA := pullback.condition
  haveI : Etale paA := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback wToB TtoBA) (inferInstance : Etale wToB)
  let paToU : Palt ⟶ Ufinal :=
    pullback.lift (paW ≫ wFst) paA (by
      calc
        (paW ≫ wFst) ≫ pU0 = paW ≫ (wFst ≫ pU0) := by rw [Category.assoc]
        _ = paW ≫ wToB := rfl
        _ = paA ≫ TtoBA := hPaltComm)
  let altToS : Palt ⟶ S := paW ≫ wSnd
  have hPaToU_fst : paToU ≫ ufFst = paW ≫ wFst := pullback.lift_fst _ _ _
  have hPaToU_snd : paToU ≫ ufSnd = paA := pullback.lift_snd _ _ _
  let Pdelta : Scheme.{u} := pullback toSourceF δ
  let pdU : Pdelta ⟶ Ufinal := pullback.fst toSourceF δ
  let pdS : Pdelta ⟶ S := pullback.snd toSourceF δ
  have hPdComm : pdU ≫ toSourceF = pdS ≫ δ := pullback.condition
  haveI : IsClosedImmersion pdU := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback toSourceF δ).flip hδ_closed
  let dToW : Pdelta ⟶ W :=
    pullback.lift (pdU ≫ ufFst) pdS (by
      calc
        (pdU ≫ ufFst) ≫ source0 = pdU ≫ (ufFst ≫ source0) := by rw [Category.assoc]
        _ = pdU ≫ toSourceF := rfl
        _ = pdS ≫ δ := hPdComm)
  have hDToW_fst : dToW ≫ wFst = pdU ≫ ufFst := pullback.lift_fst _ _ _
  have hDToW_snd : dToW ≫ wSnd = pdS := pullback.lift_snd _ _ _
  let dToPalt : Pdelta ⟶ Palt :=
    pullback.lift dToW (pdU ≫ ufSnd) (by
      calc
        dToW ≫ wToB = (dToW ≫ wFst) ≫ pU0 := by
          dsimp [wToB]
          rw [Category.assoc]
        _ = (pdU ≫ ufFst) ≫ pU0 := by rw [hDToW_fst]
        _ = pdU ≫ (ufFst ≫ pU0) := by rw [Category.assoc]
        _ = pdU ≫ (ufSnd ≫ TtoBA) := by rw [hufComm]
        _ = (pdU ≫ ufSnd) ≫ TtoBA := by rw [Category.assoc])
  have hDToAlt_fst : dToPalt ≫ paW = dToW := pullback.lift_fst _ _ _
  have hDToAlt_snd : dToPalt ≫ paA = pdU ≫ ufSnd := pullback.lift_snd _ _ _
  let altToD : Palt ⟶ Pdelta :=
    pullback.lift paToU altToS (by
      calc
        paToU ≫ toSourceF = (paW ≫ wFst) ≫ source0 := by
          dsimp [toSourceF]
          rw [← Category.assoc, hPaToU_fst]
        _ = paW ≫ (wFst ≫ source0) := by rw [Category.assoc]
        _ = paW ≫ (wSnd ≫ δ) := by rw [hWcomm]
        _ = (paW ≫ wSnd) ≫ δ := by rw [Category.assoc]
        _ = altToS ≫ δ := rfl)
  have hAltToD_fst : altToD ≫ pdU = paToU := pullback.lift_fst _ _ _
  have hAltToD_snd : altToD ≫ pdS = altToS := pullback.lift_snd _ _ _
  have hDToW_eq : altToD ≫ dToW = paW := by
    apply (IsPullback.of_hasPullback source0 δ).hom_ext
    · calc
        (altToD ≫ dToW) ≫ wFst = altToD ≫ (dToW ≫ wFst) := by rw [Category.assoc]
        _ = altToD ≫ (pdU ≫ ufFst) := by rw [hDToW_fst]
        _ = (altToD ≫ pdU) ≫ ufFst := by rw [Category.assoc]
        _ = paToU ≫ ufFst := by rw [hAltToD_fst]
        _ = paW ≫ wFst := hPaToU_fst
    · calc
        (altToD ≫ dToW) ≫ wSnd = altToD ≫ (dToW ≫ wSnd) := by rw [Category.assoc]
        _ = altToD ≫ pdS := by rw [hDToW_snd]
        _ = altToS := hAltToD_snd
        _ = paW ≫ wSnd := rfl
  have hInv1 : altToD ≫ dToPalt = 𝟙 Palt := by
    apply (IsPullback.of_hasPullback wToB TtoBA).hom_ext
    · calc
        (altToD ≫ dToPalt) ≫ paW = altToD ≫ (dToPalt ≫ paW) := by rw [Category.assoc]
        _ = altToD ≫ dToW := by rw [hDToAlt_fst]
        _ = paW := hDToW_eq
        _ = (𝟙 Palt) ≫ paW := by rw [Category.id_comp]
    · calc
        (altToD ≫ dToPalt) ≫ paA = altToD ≫ (dToPalt ≫ paA) := by rw [Category.assoc]
        _ = altToD ≫ (pdU ≫ ufSnd) := by rw [hDToAlt_snd]
        _ = (altToD ≫ pdU) ≫ ufSnd := by rw [Category.assoc]
        _ = paToU ≫ ufSnd := by rw [hAltToD_fst]
        _ = paA := hPaToU_snd
        _ = (𝟙 Palt) ≫ paA := by rw [Category.id_comp]
  have hAltToU_eq : dToPalt ≫ paToU = pdU := by
    apply (IsPullback.of_hasPullback pU0 TtoBA).hom_ext
    · calc
        (dToPalt ≫ paToU) ≫ ufFst = dToPalt ≫ (paToU ≫ ufFst) := by rw [Category.assoc]
        _ = dToPalt ≫ (paW ≫ wFst) := by rw [hPaToU_fst]
        _ = (dToPalt ≫ paW) ≫ wFst := by rw [Category.assoc]
        _ = dToW ≫ wFst := by rw [hDToAlt_fst]
        _ = pdU ≫ ufFst := hDToW_fst
    · calc
        (dToPalt ≫ paToU) ≫ ufSnd = dToPalt ≫ (paToU ≫ ufSnd) := by rw [Category.assoc]
        _ = dToPalt ≫ paA := by rw [hPaToU_snd]
        _ = pdU ≫ ufSnd := hDToAlt_snd
  have hInv2 : dToPalt ≫ altToD = 𝟙 Pdelta := by
    apply (IsPullback.of_hasPullback toSourceF δ).hom_ext
    · calc
        (dToPalt ≫ altToD) ≫ pdU = dToPalt ≫ (altToD ≫ pdU) := by rw [Category.assoc]
        _ = dToPalt ≫ paToU := by rw [hAltToD_fst]
        _ = pdU := hAltToU_eq
        _ = (𝟙 Pdelta) ≫ pdU := by rw [Category.id_comp]
    · calc
        (dToPalt ≫ altToD) ≫ pdS = dToPalt ≫ (altToD ≫ pdS) := by rw [Category.assoc]
        _ = dToPalt ≫ altToS := by rw [hAltToD_snd]
        _ = dToPalt ≫ (paW ≫ wSnd) := rfl
        _ = (dToPalt ≫ paW) ≫ wSnd := by rw [Category.assoc]
        _ = dToW ≫ wSnd := by rw [hDToAlt_fst]
        _ = pdS := hDToW_snd
        _ = (𝟙 Pdelta) ≫ pdS := by rw [Category.id_comp]
  let sAlt : Spec (.of A) ⟶ Palt :=
    pullback.lift (eT.inv ≫ iT) (𝟙 (Spec (.of A))) (by
      rw [Category.id_comp]
      simp only [TtoBA, TtoBorig, wToB, Category.assoc])
  have hsAlt_fst : sAlt ≫ paW = eT.inv ≫ iT := pullback.lift_fst _ _ _
  have hsAlt_snd : sAlt ≫ paA = 𝟙 (Spec (.of A)) := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion sAlt :=
    Stacks.AlgebraicGeometry.isOpenImmersion_of_section_of_etale paA sAlt hsAlt_snd
  let sDelta : Spec (.of A) ⟶ Pdelta := sAlt ≫ altToD
  haveI : IsIso altToD := ⟨⟨dToPalt, hInv1, hInv2⟩⟩
  haveI : IsOpenImmersion sDelta := by
    dsimp [sDelta]
    haveI : IsOpenImmersion altToD := AlgebraicGeometry.IsOpenImmersion.of_isIso altToD
    infer_instance
  have hsDelta_pdU : sDelta ≫ pdU = liftU := by
    have h1 : sAlt ≫ paToU = liftU := by
      apply (IsPullback.of_hasPullback pU0 TtoBA).hom_ext
      · calc
          (sAlt ≫ paToU) ≫ ufFst = sAlt ≫ (paToU ≫ ufFst) := by rw [Category.assoc]
          _ = sAlt ≫ (paW ≫ wFst) := by rw [hPaToU_fst]
          _ = (sAlt ≫ paW) ≫ wFst := by rw [Category.assoc]
          _ = (eT.inv ≫ iT) ≫ wFst := by rw [hsAlt_fst]
          _ = liftU0 := by simp only [liftU0, TtoU0A, TtoU0, Category.assoc]
          _ = liftU ≫ ufFst := hlift_fst.symm
      · calc
          (sAlt ≫ paToU) ≫ ufSnd = sAlt ≫ (paToU ≫ ufSnd) := by rw [Category.assoc]
          _ = sAlt ≫ paA := by rw [hPaToU_snd]
          _ = 𝟙 (Spec (.of A)) := hsAlt_snd
          _ = liftU ≫ ufSnd := hlift_snd.symm
    calc
      sDelta ≫ pdU = sAlt ≫ (altToD ≫ pdU) := by
        dsimp [sDelta]
        rw [Category.assoc]
      _ = sAlt ≫ paToU := by rw [hAltToD_fst]
      _ = liftU := h1
  have hsDelta_pdS : sDelta ≫ pdS = Tbase := by
    dsimp [sDelta]
    rw [Category.assoc, hAltToD_snd]
    change (sAlt ≫ paW) ≫ wSnd = Tbase
    rw [hsAlt_fst]
    simp only [Tbase, TtoS, Category.assoc]
  obtain ⟨Odelta, hOdelta⟩ :=
    exists_open_preimage_eq_of_isClosedImmersion pdU sDelta.opensRange
  let Psec : Scheme.{u} := pullback toChart secF
  let psU : Psec ⟶ Ufinal := pullback.fst toChart secF
  let psT : Psec ⟶ Spec (.of A) := pullback.snd toChart secF
  have hPsComm : psU ≫ toChart = psT ≫ secF := pullback.condition
  haveI : Etale psT := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback toChart secF) (inferInstance : Etale toChart)
  haveI : IsClosedImmersion secF := by
    rw [hsec_eq]
    unfold nodeAlgebraSectionSpec
    apply IsClosedImmersion.spec_of_surjective
    intro x
    refine ⟨algebraMap A (TauCeti.NodeAlgebra A (a * b)) x, ?_⟩
    exact (TauCeti.NodeAlgebra.lift (a * b) a b (by simp)).commutes x
  haveI : IsClosedImmersion psU := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback toChart secF).flip (inferInstance : IsClosedImmersion secF)
  let sSec : Spec (.of A) ⟶ Psec :=
    pullback.lift liftU (𝟙 (Spec (.of A))) (by
      rw [Category.id_comp])
  have hsSec_snd : sSec ≫ psT = 𝟙 (Spec (.of A)) := pullback.lift_snd _ _ _
  have hsSec_fst : sSec ≫ psU = liftU := pullback.lift_fst _ _ _
  haveI : IsOpenImmersion sSec :=
    Stacks.AlgebraicGeometry.isOpenImmersion_of_section_of_etale psT sSec hsSec_snd
  obtain ⟨Osec, hOsec⟩ :=
    exists_open_preimage_eq_of_isClosedImmersion psU sSec.opensRange
  let O : Ufinal.Opens := Odelta ⊓ Osec
  let U : Scheme.{u} := AlgebraicGeometry.Scheme.Opens.toScheme O
  let inclU : U ⟶ Ufinal := AlgebraicGeometry.Scheme.Opens.ι O
  haveI : Etale inclU := inferInstance
  have hliftU_mem : ∀ t : Spec (.of A), liftU t ∈ O := by
    intro t
    have h1 : sDelta t ∈ sDelta.opensRange := ⟨t, rfl⟩
    have h2 : sSec t ∈ sSec.opensRange := ⟨t, rfl⟩
    have hd : pdU (sDelta t) = liftU t := by
      change (sDelta ≫ pdU) t = liftU t
      rw [hsDelta_pdU]
    have hs : psU (sSec t) = liftU t := by
      change (sSec ≫ psU) t = liftU t
      rw [hsSec_fst]
    have hd' : pdU (sDelta t) ∈ Odelta := by
      rw [← Scheme.Hom.mem_preimage, hOdelta]
      exact h1
    have hs' : psU (sSec t) ∈ Osec := by
      rw [← Scheme.Hom.mem_preimage, hOsec]
      exact h2
    rw [hd] at hd'
    rw [hs] at hs'
    exact ⟨hd', hs'⟩
  have hRange : Set.range liftU.base ⊆ Set.range inclU.base := by
    rintro x ⟨t, rfl⟩
    exact ⟨⟨liftU t, hliftU_mem t⟩, rfl⟩
  let lift : Spec (.of A) ⟶ U := IsOpenImmersion.lift inclU liftU hRange
  have hlift_ι : lift ≫ inclU = liftU := IsOpenImmersion.lift_fac inclU liftU hRange
  let toSourceU : U ⟶ C := inclU ≫ toSourceF
  let toChartU : U ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b))) :=
    inclU ≫ toChart
  haveI : Etale toSourceU := by
    dsimp [toSourceU]
    infer_instance
  haveI : Etale toChartU := by
    dsimp [toChartU]
    infer_instance
  have hpreDelta : pdU ⁻¹ᵁ O = sDelta.opensRange := by
    apply le_antisymm
    · rw [← hOdelta]
      exact Scheme.Hom.preimage_mono pdU inf_le_left
    · intro x hx
      have hxr : x ∈ Set.range sDelta.base := by
        rwa [← Scheme.Hom.coe_opensRange]
      obtain ⟨t, rfl⟩ := hxr
      rw [Scheme.Hom.mem_preimage]
      have hlt : pdU (sDelta t) = liftU t := by
        have := congrArg (fun f : Spec (.of A) ⟶ Ufinal => f t) hsDelta_pdU
        exact this
      rw [hlt]
      exact hliftU_mem t
  have hpreSec : psU ⁻¹ᵁ O = sSec.opensRange := by
    apply le_antisymm
    · rw [← hOsec]
      exact Scheme.Hom.preimage_mono psU inf_le_right
    · intro x hx
      have hxr : x ∈ Set.range sSec.base := by
        rwa [← Scheme.Hom.coe_opensRange]
      obtain ⟨t, rfl⟩ := hxr
      rw [Scheme.Hom.mem_preimage]
      have hlt : psU (sSec t) = liftU t := by
        have := congrArg (fun f : Spec (.of A) ⟶ Ufinal => f t) hsSec_fst
        exact this
      rw [hlt]
      exact hliftU_mem t
  obtain ⟨rhoDelta, hsqDelta⟩ :=
    Stacks.AlgebraicGeometry.exists_isPullback_of_preimage_eq_opensRange pdU sDelta hpreDelta
  obtain ⟨rhoSec, hsqSec⟩ :=
    Stacks.AlgebraicGeometry.exists_isPullback_of_preimage_eq_opensRange psU sSec hpreSec
  have hrhoDelta : rhoDelta = lift := by
    apply (cancel_mono inclU).mp
    calc
      rhoDelta ≫ inclU = sDelta ≫ pdU := hsqDelta.w
      _ = liftU := hsDelta_pdU
      _ = lift ≫ inclU := hlift_ι.symm
  have hrhoSec : rhoSec = lift := by
    apply (cancel_mono inclU).mp
    calc
      rhoSec ≫ inclU = sSec ≫ psU := hsqSec.w
      _ = liftU := hsSec_fst
      _ = lift ≫ inclU := hlift_ι.symm
  have hsqDelta' : IsPullback lift sDelta inclU pdU := by
    rw [← hrhoDelta]
    exact hsqDelta
  have hsqSec' : IsPullback lift sSec inclU psU := by
    rw [← hrhoSec]
    exact hsqSec
  have hsqDeltaFinal : IsPullback lift Tbase toSourceU δ := by
    have hbase := IsPullback.of_hasPullback toSourceF δ
    have hpaste := hsqDelta'.paste_vert hbase
    simpa only [pdS, hsDelta_pdS, toSourceU, Category.assoc] using hpaste
  have hsqSecFinal : IsPullback lift (𝟙 (Spec (.of A))) toChartU (nodeAlgebraSectionSpec A a b) := by
    have hbase := IsPullback.of_hasPullback toChart secF
    have hpaste := hsqSec'.paste_vert hbase
    simpa only [psT, hsSec_snd, Category.id_comp, toChartU, Category.assoc, hsec_eq] using hpaste
  have hlift_sourceU : lift ≫ toSourceU = Tbase ≫ δ := by
    calc
      lift ≫ toSourceU = (lift ≫ inclU) ≫ toSourceF := by
        dsimp [toSourceU]
        rw [Category.assoc]
      _ = liftU ≫ toSourceF := by rw [hlift_ι]
      _ = Tbase ≫ δ := hlift_source
  have hδs_mem : δ s ∈ Set.range toSourceU.base := by
    obtain ⟨t, ht⟩ := hs_mem
    refine ⟨lift t, ?_⟩
    have h := congrArg (fun f : Spec (.of A) ⟶ C => f t) hlift_sourceU
    calc
      toSourceU (lift t) = (lift ≫ toSourceU) t :=
        (Scheme.Hom.comp_apply lift toSourceU t).symm
      _ = (Tbase ≫ δ) t := h
      _ = δ (Tbase t) := Scheme.Hom.comp_apply Tbase δ t
      _ = δ s := by rw [ht]
  have hcommU : toSourceU ≫ f = toChartU ≫ chartNodeToA ≫ Tbase := by
    calc
      toSourceU ≫ f = inclU ≫ (toSourceF ≫ f) := by
        dsimp [toSourceU]
        rw [Category.assoc]
      _ = inclU ≫ (toChart ≫ chartNodeToA ≫ Tbase) := by rw [htoChart_comm]
      _ = (inclU ≫ toChart) ≫ chartNodeToA ≫ Tbase := by
        simp only [Category.assoc]
  refine ⟨A, inferInstance, Tbase, inferInstance, a, b, hs_mem, U, toSourceU, toChartU,
    lift, inferInstance, inferInstance, hcommU, hδs_mem, hlift_sourceU, hsqDeltaFinal,
    hsqSecFinal⟩


open TauCeti TensorProduct

variable {base : Type u} [CommRing base]
variable {A : Type u} [CommRing A] [Algebra base A]

section Pushout

variable {h : base}

/-- The coefficient map of the chart: the composite `base → A → NodeAlgebra A (a * b)`. -/
noncomputable def etaleChartsCoeff (a b : A) :
    base →+* NodeAlgebra A (a * b) :=
  (algebraMap A (NodeAlgebra A (a * b))).comp (algebraMap base A)

/-- The two coordinates of the nodal chart over `base`, mapped into the nodal algebra
over `A`. -/
noncomputable def etaleChartsCoords (a b : A) : Fin 2 → NodeAlgebra A (a * b) :=
  ![NodeAlgebra.coord (a * b) 0, NodeAlgebra.coord (a * b) 1]

/-- The two coordinates multiply to the image of `h` under the coefficient map. -/
theorem etaleChartsCoords_mul (a b : A) (hab : a * b = algebraMap base A h) :
    etaleChartsCoords a b 0 * etaleChartsCoords a b 1 =
      @algebraMap base (NodeAlgebra A (a * b)) _ _ (etaleChartsCoeff a b).toAlgebra h := by
  show NodeAlgebra.coord (a * b) 0 * NodeAlgebra.coord (a * b) 1 = _
  rw [NodeAlgebra.coord_zero_mul_coord_one]
  exact (congrArg (algebraMap A (NodeAlgebra A (a * b))) hab).trans
    (RingHom.congr_fun (RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b)) h).symm

/-- The scalar-tower law for the two factors of the tensor product, as a plain equality
of tensors. -/
theorem etaleChartsScalarTmul (r : base) :
    (algebraMap base A r) ⊗ₜ[base] (1 : Stacks.nodalChartRing base h) =
      (1 : A) ⊗ₜ[base] (algebraMap base (Stacks.nodalChartRing base h) r) := by
  have hscalar := RingHom.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := base) (A := A) (B := Stacks.nodalChartRing base h)) r
  rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    at hscalar
  exact hscalar

/-- The chart ring map of the smoothing family along `Spec A → Spec base`: the ring map
from the nodal chart over `base` to the nodal algebra over `A` at parameter `a * b`,
sending the two coordinates to the two coordinates and restricting on `base` to the
coefficient map. -/
noncomputable def etaleChartsRingHom (a b : A) (hab : a * b = algebraMap base A h) :
    Stacks.nodalChartRing base h →+* NodeAlgebra A (a * b) :=
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  (Stacks.nodalLift (R := base) (h := h) (B := NodeAlgebra A (a * b))
    (etaleChartsCoords a b) (etaleChartsCoords_mul a b hab)).toRingHom

/-- The chart ring map sends the image of a scalar to its image under the coefficient
map. -/
@[simp]
theorem etaleChartsRingHom_apply_algebraMap (a b : A) (hab : a * b = algebraMap base A h)
    (r : base) :
    etaleChartsRingHom a b hab (algebraMap base (Stacks.nodalChartRing base h) r) =
      algebraMap A (NodeAlgebra A (a * b)) (algebraMap base A r) := by
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  exact (Stacks.nodalLift (R := base) (h := h) (B := NodeAlgebra A (a * b))
    (etaleChartsCoords a b) (etaleChartsCoords_mul a b hab)).commutes r

/-- The chart ring map respects the scalars: its restriction to `base` is the given
coefficient map `base → A → NodeAlgebra A (a * b)`. -/
@[simp]
theorem etaleChartsRingHom_comp (a b : A) (hab : a * b = algebraMap base A h) :
    (etaleChartsRingHom a b hab).comp (algebraMap base (Stacks.nodalChartRing base h)) =
      (algebraMap A (NodeAlgebra A (a * b))).comp (algebraMap base A) :=
  RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, etaleChartsRingHom_apply_algebraMap]

/-- The chart ring map sends the first coordinate to the first coordinate. -/
@[simp]
theorem etaleChartsRingHom_nodalGen_zero (a b : A) (hab : a * b = algebraMap base A h) :
    etaleChartsRingHom a b hab (Stacks.nodalGen base h 0) = NodeAlgebra.coord (a * b) 0 := by
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  exact Stacks.nodalLift_nodalGen (R := base) (h := h) (B := NodeAlgebra A (a * b))
    (etaleChartsCoords a b) (etaleChartsCoords_mul a b hab) 0

/-- The chart ring map sends the second coordinate to the second coordinate. -/
@[simp]
theorem etaleChartsRingHom_nodalGen_one (a b : A) (hab : a * b = algebraMap base A h) :
    etaleChartsRingHom a b hab (Stacks.nodalGen base h 1) = NodeAlgebra.coord (a * b) 1 := by
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  exact Stacks.nodalLift_nodalGen (R := base) (h := h) (B := NodeAlgebra A (a * b))
    (etaleChartsCoords a b) (etaleChartsCoords_mul a b hab) 1

/-- The universal property of the nodal algebra, applied to the pair of right tensor
inclusions of the two coordinates of the chart over `base`: the induced ring map out of
the nodal algebra into the tensor product. -/
noncomputable def nodePushoutRingMap (a b : A) (hab : a * b = algebraMap base A h) :
    NodeAlgebra A (a * b) →+* A ⊗[base] Stacks.nodalChartRing base h :=
  NodeAlgebra.liftRingHom Algebra.TensorProduct.includeLeftRingHom
    (Algebra.TensorProduct.includeRight (R := base) (A := A) (B := Stacks.nodalChartRing base h)
      (Stacks.nodalGen base h 0))
    (Algebra.TensorProduct.includeRight (R := base) (A := A) (B := Stacks.nodalChartRing base h)
      (Stacks.nodalGen base h 1))
    (by
      rw [← map_mul, Stacks.nodalGen_zero_mul_nodalGen_one,
        Algebra.TensorProduct.includeRight_apply, hab, ← etaleChartsScalarTmul,
        Algebra.TensorProduct.includeLeftRingHom_apply])

/-- The pushout map restricts on `A` to the left factor of the tensor product. -/
@[simp]
theorem nodePushoutRingMap_apply_algebraMap (a b : A) (hab : a * b = algebraMap base A h)
    (r : A) :
    nodePushoutRingMap a b hab (algebraMap A (NodeAlgebra A (a * b)) r) =
      r ⊗ₜ[base] (1 : Stacks.nodalChartRing base h) :=
  NodeAlgebra.liftRingHom_algebraMap _ _ _ _ r

/-- The pushout map sends the first coordinate to the first right tensor inclusion. -/
@[simp]
theorem nodePushoutRingMap_coord_zero (a b : A) (hab : a * b = algebraMap base A h) :
    nodePushoutRingMap a b hab (NodeAlgebra.coord (a * b) 0) =
      (Algebra.TensorProduct.includeRight (R := base) (A := A)
        (B := Stacks.nodalChartRing base h)) (Stacks.nodalGen base h 0) := by
  dsimp only [nodePushoutRingMap]
  rw [NodeAlgebra.liftRingHom_coord]
  rfl

/-- The pushout map sends the second coordinate to the second right tensor inclusion. -/
@[simp]
theorem nodePushoutRingMap_coord_one (a b : A) (hab : a * b = algebraMap base A h) :
    nodePushoutRingMap a b hab (NodeAlgebra.coord (a * b) 1) =
      (Algebra.TensorProduct.includeRight (R := base) (A := A)
        (B := Stacks.nodalChartRing base h)) (Stacks.nodalGen base h 1) := by
  dsimp only [nodePushoutRingMap]
  rw [NodeAlgebra.liftRingHom_coord]
  rfl

/-- The chart ring map composed with the pushout map is the inclusion of the right
factor of the tensor product. -/
theorem nodePushoutRingMap_comp_etaleChartsRingHom (a b : A)
    (hab : a * b = algebraMap base A h) :
    (nodePushoutRingMap a b hab).comp (etaleChartsRingHom a b hab) =
      (Algebra.TensorProduct.includeRight (R := base) (A := A)
        (B := Stacks.nodalChartRing base h)).toRingHom := by
  letI : CommRing (A ⊗[base] Stacks.nodalChartRing base h) := inferInstance
  apply Stacks.nodalChartRing_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, etaleChartsRingHom_apply_algebraMap,
      nodePushoutRingMap_apply_algebraMap, etaleChartsScalarTmul]
    rfl
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [RingHom.comp_apply]
    · rw [etaleChartsRingHom_nodalGen_zero, nodePushoutRingMap_coord_zero]
      rfl
    · rw [etaleChartsRingHom_nodalGen_one, nodePushoutRingMap_coord_one]
      rfl

/-- The forward map of the pushout isomorphism: the ring map out of the tensor product
induced by the two chart maps. -/
noncomputable def nodePushoutAlgHom (a b : A) (hab : a * b = algebraMap base A h) :
    A ⊗[base] Stacks.nodalChartRing base h →+* NodeAlgebra A (a * b) :=
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  letI : IsScalarTower base A (NodeAlgebra A (a * b)) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b))
  letI : Algebra (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) :=
    (etaleChartsRingHom a b hab).toAlgebra
  letI : IsScalarTower base (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) :=
    IsScalarTower.of_algebraMap_eq'
      (show @algebraMap base (NodeAlgebra A (a * b)) _ _ (etaleChartsCoeff a b).toAlgebra =
          (@algebraMap (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) _ _
            (etaleChartsRingHom a b hab).toAlgebra).comp
            (algebraMap base (Stacks.nodalChartRing base h)) by
        rw [RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b),
          RingHom.algebraMap_toAlgebra (etaleChartsRingHom a b hab)]
        exact (etaleChartsRingHom_comp a b hab).symm)
  (Algebra.TensorProduct.lift
    { algebraMap A (NodeAlgebra A (a * b)) with commutes' := fun _ => rfl }
    { etaleChartsRingHom a b hab with
      commutes' := fun r =>
        have h1 := etaleChartsRingHom_apply_algebraMap a b hab r
        have h2 := RingHom.congr_fun (RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b)) r
        h1.trans h2.symm }
    (fun _ _ => Commute.all _ _)).toRingHom

/-- The forward map of the pushout isomorphism on a pure tensor. -/
@[simp]
theorem nodePushoutAlgHom_tmul (a b : A) (hab : a * b = algebraMap base A h)
    (x : A) (y : Stacks.nodalChartRing base h) :
    nodePushoutAlgHom a b hab (x ⊗ₜ[base] y) =
      algebraMap A (NodeAlgebra A (a * b)) x * etaleChartsRingHom a b hab y := by
  letI : Algebra base (NodeAlgebra A (a * b)) := (etaleChartsCoeff a b).toAlgebra
  letI : IsScalarTower base A (NodeAlgebra A (a * b)) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b))
  letI : Algebra (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) :=
    (etaleChartsRingHom a b hab).toAlgebra
  letI : IsScalarTower base (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) :=
    IsScalarTower.of_algebraMap_eq' (by
      show @algebraMap base (NodeAlgebra A (a * b)) _ _ (etaleChartsCoeff a b).toAlgebra =
          (@algebraMap (Stacks.nodalChartRing base h) (NodeAlgebra A (a * b)) _ _
            (etaleChartsRingHom a b hab).toAlgebra).comp
            (algebraMap base (Stacks.nodalChartRing base h))
      rw [RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b),
        RingHom.algebraMap_toAlgebra (etaleChartsRingHom a b hab)]
      exact (etaleChartsRingHom_comp a b hab).symm)
  exact Algebra.TensorProduct.lift_tmul
    (f := { algebraMap A (NodeAlgebra A (a * b)) with commutes' := fun _ => rfl })
    (g := { etaleChartsRingHom a b hab with
      commutes' := fun r =>
        have h1 := etaleChartsRingHom_apply_algebraMap a b hab r
        have h2 := RingHom.congr_fun (RingHom.algebraMap_toAlgebra (etaleChartsCoeff a b)) r
        h1.trans h2.symm })
    (hfg := fun _ _ => Commute.all _ _) x y

/-- The induced ring isomorphism between `A ⊗[base] nodalChartRing base h` and
`NodeAlgebra A (a * b)`. -/
noncomputable def nodePushoutRingEquiv (a b : A) (hab : a * b = algebraMap base A h) :
    A ⊗[base] Stacks.nodalChartRing base h ≃+* NodeAlgebra A (a * b) where
  toFun := nodePushoutAlgHom a b hab
  invFun := nodePushoutRingMap a b hab
  map_mul' := map_mul (nodePushoutAlgHom a b hab)
  map_add' := map_add (nodePushoutAlgHom a b hab)
  left_inv := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      show nodePushoutRingMap a b hab (nodePushoutAlgHom a b hab (x ⊗ₜ[base] y)) =
        x ⊗ₜ[base] y
      rw [nodePushoutAlgHom_tmul, map_mul, nodePushoutRingMap_apply_algebraMap,
        show nodePushoutRingMap a b hab (etaleChartsRingHom a b hab y) =
            (Algebra.TensorProduct.includeRight (R := base) (A := A)
              (B := Stacks.nodalChartRing base h)) y from
          RingHom.congr_fun (nodePushoutRingMap_comp_etaleChartsRingHom a b hab) y,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv := fun y =>
    DFunLike.congr_fun
      (NodeAlgebra.ringHom_ext (A := NodeAlgebra A (a * b))
        (f := (nodePushoutAlgHom a b hab).comp (nodePushoutRingMap a b hab))
        (g := RingHom.id (NodeAlgebra A (a * b)))
        (hR := fun r => by
          rw [RingHom.comp_apply, nodePushoutRingMap_apply_algebraMap,
            nodePushoutAlgHom_tmul, map_one, mul_one, RingHom.id_apply])
        (h₀ := by
          rw [RingHom.comp_apply, nodePushoutRingMap_coord_zero,
            Algebra.TensorProduct.includeRight_apply, nodePushoutAlgHom_tmul,
            map_one, etaleChartsRingHom_nodalGen_zero, one_mul, RingHom.id_apply])
        (h₁ := by
          rw [RingHom.comp_apply, nodePushoutRingMap_coord_one,
            Algebra.TensorProduct.includeRight_apply, nodePushoutAlgHom_tmul,
            map_one, etaleChartsRingHom_nodalGen_one, one_mul, RingHom.id_apply])) y

end Pushout


end HodgeAtoms.Stack
