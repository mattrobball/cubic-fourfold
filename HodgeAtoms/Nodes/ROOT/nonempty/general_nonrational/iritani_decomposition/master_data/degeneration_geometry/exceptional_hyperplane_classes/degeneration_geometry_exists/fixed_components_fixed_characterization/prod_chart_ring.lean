module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "V[" XX "," AA "]" => pullback ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom)
local notation "inclV[" XX "," AA "]" => (pullback.lift
  (pullback.fst ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (AA).1.ι)
  (pullback.snd ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι)
  (by simp only [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm) :
  V[XX,AA] ⟶ (XX ⊗ PL).left)
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0
/-- The `ℂ`-algebra structure on sections over an affine open, from the structure
morphism to `Spec ℂ`. -/
noncomputable instance prodChartAlgebra (X : Over S) (A : X.left.affineOpens) :
    Algebra ℂ Γ(X.left, A.1) :=
  ((X.hom.appLE ⊤ A.1 le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra

/-- The `ℂ`-algebra structure on sections over `D0` in the projective line `P1` over `ℂ` (the
fibre product over `Spec ℤ` of `Spec ℂ` with `P^1` over `ℤ`), where `D0` is the preimage under
the second projection of the basic open `D+(X_0)`: induced by the structure morphism
`P1 -> Spec ℂ`, as the general chart algebra applied to `P1` and the affine open `D0`. -/
noncomputable instance prodChartAlgebraD0 : Algebra ℂ Γ((PL).left, D0) :=
  prodChartAlgebra PL ⟨D0, by
    haveI : IsAffineHom π₂ :=
      Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂⟩

/-- The product chart over an affine open `A` of `X`, identified with `Spec` of the
tensor product of the coordinate rings. -/
noncomputable def prodChartViso (X : Over S) (A : X.left.affineOpens) :
    V[X,A] ≅ Spec (CommRingCat.of (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))) := by
  have hD0 : IsAffineOpen D0 := by
    haveI : IsAffineHom π₂ :=
      Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂
  haveI := A.2
  haveI := hD0
  have hAfac : A.2.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) =
      A.1.ι ≫ X.hom := by
    exact (Stacks.AlgebraicGeometry.IsAffineOpen.ι_comp_eq_isoSpec_hom_comp_SpecMap
      X.hom A.2).symm
  have hDfac : hD0.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) =
      (D0).ι ≫ (PL).hom := by
    exact (Stacks.AlgebraicGeometry.IsAffineOpen.ι_comp_eq_isoSpec_hom_comp_SpecMap
      (PL).hom hD0).symm
  set homV : V[X,A] ⟶ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    pullback.lift (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.2.isoSpec.hom)
      (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ hD0.isoSpec.hom)
      (by
        simp only [Category.assoc, hAfac, pullback.condition]
        try exact (congrArg (fun k => pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ k)
          hDfac.symm).trans (Category.assoc _ _ _).symm) with hhomVdef
  set invV : pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ⟶ V[X,A] :=
    pullback.lift (pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ A.2.isoSpec.inv)
      (pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ hD0.isoSpec.inv)
      (by
        have eA : A.2.isoSpec.inv ≫ (A.1.ι ≫ X.hom) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) := by
          rw [← hAfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have eD : hD0.isoSpec.inv ≫ ((D0).ι ≫ (PL).hom) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) := by
          rw [← hDfac, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          rfl
        calc (pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
            A.2.isoSpec.inv) ≫ (A.1.ι ≫ X.hom)
            = pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              (A.2.isoSpec.inv ≫ (A.1.ι ≫ X.hom)) := Category.assoc _ _ _
          _ = pullback.fst
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))) :=
            congrArg _ eA
          _ = pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0))) :=
            pullback.condition
          _ = pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
              (hD0.isoSpec.inv ≫ ((D0).ι ≫ (PL).hom)) :=
            congrArg _ eD.symm
          _ = (pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
              (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
            hD0.isoSpec.inv) ≫ ((D0).ι ≫ (PL).hom) := (Category.assoc _ _ _).symm) with hinvVdef
  have hhom_fst : homV ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.2.isoSpec.hom :=
    pullback.lift_fst _ _ _
  have hhom_snd : homV ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ hD0.isoSpec.hom :=
    pullback.lift_snd _ _ _
  have hinv_fst : invV ≫ pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) =
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ A.2.isoSpec.inv :=
    pullback.lift_fst _ _ _
  have hinv_snd : invV ≫ pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) =
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫ hD0.isoSpec.inv :=
    pullback.lift_snd _ _ _
  have stepA : homV ≫ (pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
      A.2.isoSpec.inv) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.2.isoSpec.inv) hhom_fst)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.hom_inv_id A.2.isoSpec)).trans (Category.comp_id _))
  have stepA' : homV ≫ (pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) ≫
      hD0.isoSpec.inv) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hD0.isoSpec.inv) hhom_snd)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.hom_inv_id hD0.isoSpec)).trans (Category.comp_id _))
  have stepB : invV ≫ (pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫
        A.2.isoSpec.hom) =
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.2.isoSpec.hom) hinv_fst)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.inv_hom_id A.2.isoSpec)).trans (Category.comp_id _))
  have stepB' : invV ≫ (pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫
        hD0.isoSpec.hom) =
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hD0.isoSpec.hom) hinv_snd)).trans
      (Category.assoc _ _ _)).trans
      ((congrArg _ (Iso.inv_hom_id hD0.isoSpec)).trans (Category.comp_id _))
  have hhom_inv : homV ≫ invV = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, hinv_fst, hinv_snd, stepA, stepA', Category.id_comp]
  have hinv_hom : invV ≫ homV = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hhom_fst, stepB, Category.id_comp]
    · rw [Category.assoc, hhom_snd]
      exact stepB'.trans (Category.id_comp _).symm
  let e1 : V[X,A] ≅ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, A.1))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ((PL).left, D0)))) :=
    ⟨homV, invV, hhom_inv, hinv_hom⟩
  exact e1 ≪≫ pullbackSpecIso ℂ Γ(X.left, A.1) Γ((PL).left, D0)


/-- The ring isomorphism from sections over `D0` in the projective line `P1` over `ℂ` (the fibre
product over `Spec ℤ` of `Spec ℂ` with `P^1` over `ℤ`), where `D0` is the preimage under the
second projection of the basic open `D+(X_0)`, to the global sections of the open subscheme
`D0` of `P1`: identify `D0` with the image of `⊤` under `D0.ι`, then apply `D0.ι.appIso ⊤`. -/
noncomputable def prodChartRestrictD0 : Γ((PL).left, D0) ≅ Γ((D0).toScheme, ⊤) :=
  eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
    ((D0).ι.appIso ⊤)

/-- The two `ℂ`-algebra structures on sections of the standard chart (transported
from the tensor product, and from the structure morphism) have the same algebra map. -/
theorem prodChartAlgebraMapEq (c : ℂ) :
    @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c =
      @algebraMap ℂ Γ((PL).left, D0) _ _ prodChartAlgebraD0 c :=
  (plChartAlgebraMapPsi c).trans (plChartPsi_algebraMap_struct c)

/-- The endpoint evaluation on sections of the standard chart, as a ring map to
sections over an affine open of `X`. -/
noncomputable def prodChartEps0Ring (X : Over S) (A : X.left.affineOpens) :
    Γ((PL).left, D0) →+* Γ(X.left, A.1) :=
  (algebraMap ℂ Γ(X.left, A.1)).comp
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).comp
      (plChartEndpoint.appTop.hom.comp prodChartRestrictD0.hom.hom))

/-- The endpoint evaluation on sections of the standard chart, as a `ℂ`-algebra map. -/
noncomputable def prodChartEval0D0 (X : Over S) (A : X.left.affineOpens) :
    Γ((PL).left, D0) →ₐ[ℂ] Γ(X.left, A.1) :=
  AlgHom.mk' (prodChartEps0Ring X A) (by
    intro c x
    have hend : plChartEndpoint ≫ (D0).ι ≫ (PL).hom = 𝟙 S :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (PL).hom) plChartEndpointIota)).trans
        (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    have hnat : ∀ z : Γ((PL).left, ⊤), ((D0).ι.appIso ⊤).hom.hom
        ((PL).left.presheaf.map (homOfLE le_top).op z) = (D0).ι.appTop.hom z := by
      intro z
      have step3 : ∀ (e' : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ ⊤)
          (w : Γ((PL).left, ⊤)),
          ((D0).ι.appLE ⊤ ⊤ e').hom w = (D0).ι.appTop.hom w := by
        intro e' w
        have hid : (homOfLE e').op =
            𝟙 (Opposite.op (⊤ : (D0).toScheme.Opens)) := Subsingleton.elim _ _
        show ((D0).toScheme.presheaf.map (homOfLE e').op).hom
            ((D0).ι.appTop.hom w) = (D0).ι.appTop.hom w
        refine (congrArg (fun m => ((D0).toScheme.presheaf.map m).hom
          ((D0).ι.appTop.hom w)) hid).trans ?_
        simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]
      have step1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        ((D0).ι.appIso_hom' ⊤)) ((PL).left.presheaf.map (homOfLE le_top).op z)
      have step2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.Hom.map_appLE (f := (D0).ι)
          (e := (Scheme.Hom.preimage_image_eq (D0).ι ⊤).ge)
          (i := (homOfLE le_top).op))) z
      exact step1.trans (step2.trans (step3 _ z))
    have hcast : ∀ (U V : (PL).left.Opens) (h : U = V) (w : Γ((PL).left, ⊤)),
        (eqToHom (congrArg (fun U => Γ((PL).left, U)) h.symm)).hom
          ((PL).left.presheaf.map (homOfLE le_top).op w) =
        (PL).left.presheaf.map (homOfLE le_top).op w := by
      intro U V h w
      cases h
      rfl
    have h1 : prodChartRestrictD0.hom.hom
        (((PL).hom.appLE ⊤ D0 le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) =
        (D0).ι.appTop.hom ((PL).hom.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
      show ((D0).ι.appIso ⊤).hom.hom
          ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
            ((PL).left.presheaf.map (homOfLE le_top).op
              ((PL).hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)))) = _
      exact (congrArg _ (hcast _ _ plChartImageTop _)).trans (hnat _)
    have key : prodChartEps0Ring X A (@algebraMap ℂ Γ((PL).left, D0) _ _ prodChartAlgebraD0 c) =
        algebraMap ℂ Γ(X.left, A.1) c := by
      show algebraMap ℂ Γ(X.left, A.1) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
          (plChartEndpoint.appTop.hom (prodChartRestrictD0.hom.hom
            (((PL).hom.appLE ⊤ D0 le_top).hom
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))))) =
        algebraMap ℂ Γ(X.left, A.1) c
      refine congrArg _ ?_
      rw [h1]
      refine ((congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) hend)).trans ?_
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
        RingHom.id_apply, Scheme.Hom.id_appTop] using
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of ℂ)))) c
    simp only [Algebra.smul_def, map_mul]
    rw [key])

/-- Evaluation at the zero slice on the tensor product chart ring. -/
noncomputable def prodChartEval0 (X : Over S) (A : X.left.affineOpens) :
    (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) →ₐ[ℂ] Γ(X.left, A.1) :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ Γ(X.left, A.1)) (prodChartEval0D0 X A)
    (fun a d => mul_comm _ _)

/-- Sections on the product chart open, identified with the tensor product of the
coordinate rings. -/
noncomputable def prodChartRingIso (X : Over S) (A : X.left.affineOpens) :
    Γ((X ⊗ PL).left, UA[X,A]) ≃+* (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :=
  (eqToIso (congrArg (fun U => Γ((X ⊗ PL).left, U))
      (show UA[X,A] = (UA[X,A]).ι ''ᵁ ⊤ from by
        rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι])) ≪≫
    ((UA[X,A]).ι.appIso ⊤) ≪≫
    Scheme.Γ.mapIso (Classical.choose (prodChartIsoExists X A)).op ≪≫
    (Scheme.Γ.mapIso (prodChartViso X A).op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).commRingCatIsoToRingEquiv

/-- The chart coordinate `s` on the product chart. -/
noncomputable def prodChartS (X : Over S) (A : X.left.affineOpens) :
    Γ((X ⊗ PL).left, UA[X,A]) :=
  (prodChartRingIso X A).symm (1 ⊗ₜ[ℂ] plChartS0)

/-- Pullback of sections from `X` to the product chart. -/
noncomputable def prodChartInclA (X : Over S) (A : X.left.affineOpens) :
    Γ(X.left, A.1) →+* Γ((X ⊗ PL).left, UA[X,A]) :=
  (prodChartRingIso X A).symm.toRingHom.comp
    ((Algebra.TensorProduct.includeLeft : Γ(X.left, A.1) →ₐ[ℂ] (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))).toRingHom)

theorem prodChartRingIso_inclA (X : Over S) (A : X.left.affineOpens) (a : Γ(X.left, A.1)) :
    prodChartRingIso X A (prodChartInclA X A a) =
      (Algebra.TensorProduct.includeLeft : Γ(X.left, A.1) →ₐ[ℂ]
        (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))) a := by
  simp [prodChartInclA]


/-- The first projection of the product chart isomorphism: over the base, the
chart isomorphism `prodChartViso` is given by the first projection to `Spec`
of the sections on `A`. -/
theorem prodChartViso_hom_fst_spec (X : Over S) (A : X.left.affineOpens) :
    (prodChartViso X A).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom)) =
      pullback.fst (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ A.2.isoSpec.hom := by
  unfold prodChartViso
  simp only [Iso.trans_hom]
  rw [Category.assoc, pullbackSpecIso_hom_fst]
  simp only [pullback.lift_fst]

/-- The second projection of the product chart isomorphism. -/
theorem prodChartViso_hom_snd_spec (X : Over S) (A : X.left.affineOpens)
    (hD0 : IsAffineOpen D0) :
    (prodChartViso X A).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)) =
      pullback.snd (A.1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ hD0.isoSpec.hom := by
  unfold prodChartViso
  simp only [Iso.trans_hom]
  rw [Category.assoc]
  erw [pullbackSpecIso_hom_snd]
  simp only [pullback.lift_snd]
  rfl

theorem prodChartRingIso_s (X : Over S) (A : X.left.affineOpens) :
    prodChartRingIso X A (prodChartS X A) = 1 ⊗ₜ[ℂ] plChartS0 := by
  simp [prodChartS]


/-- The endpoint evaluation on the standard chart sends the chart coordinate
`s = X₁/X₀` to `0`. -/
theorem prodChartEval0D0_s0 (X : Over S) (A : X.left.affineOpens) :
    prodChartEval0D0 X A plChartS0 = 0 := by
  have hpair : ∀ y : Γ((PL).left, (D0).ι ''ᵁ ⊤),
      (eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom
        ((eqToHom (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)).hom y) = y := by
    intro y
    have heq : eqToHom ((congrArg (fun U => Γ((PL).left, U)) plChartImageTop).trans
        (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)) =
        𝟙 Γ((PL).left, (D0).ι ''ᵁ ⊤) := eqToHom_refl _ _
    refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (eqToHom_trans (congrArg (fun U => Γ((PL).left, U)) plChartImageTop)
        (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm))) y).trans ?_
    simpa only [CommRingCat.hom_id, RingHom.id_apply] using
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom heq) y
  have hinv : ∀ z : Γ((D0).toScheme, ⊤), ((D0).ι.appIso ⊤).hom.hom
      (((D0).ι.appIso ⊤).symm.hom.hom z) = z := by
    intro z
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.symm_hom,
      CommRingCat.hom_id, RingHom.id_apply] using
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.inv_hom_id ((D0).ι.appIso ⊤))) z
  have hres : prodChartRestrictD0.hom.hom plChartS0 =
      plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA)) := by
    rw [← plChartPsiAlgEquiv_s0, plChartPsiAlgEquiv_apply]
    show ((eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm) ≪≫
        ((D0).ι.appIso ⊤)).hom).hom (plChartPsi (1 ⊗ₜ[ℤ] plChartTA)) = _
    exact plChartRestrictPsi_apply _
  show prodChartEps0Ring X A plChartS0 = 0
  show algebraMap ℂ Γ(X.left, A.1) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      (plChartEndpoint.appTop.hom (prodChartRestrictD0.hom.hom plChartS0))) = 0
  rw [hres, plChartEndpoint_appTop_s0]
  simp

/-- Evaluation at the zero slice on the tensor chart ring sends the chart
coordinate to `0`. -/
theorem prodChartEval0_sU (X : Over S) (A : X.left.affineOpens) :
    prodChartEval0 X A (1 ⊗ₜ[ℂ] plChartS0) = 0 := by
  have h := Algebra.TensorProduct.lift_tmul (AlgHom.id ℂ Γ(X.left, A.1))
    (prodChartEval0D0 X A) (fun a d => mul_comm _ _) (1 : Γ(X.left, A.1)) plChartS0
  rw [map_one, prodChartEval0D0_s0, mul_zero] at h
  exact h

/-- The ring isomorphism of the product chart sends the pullback of a section
on `A` along the first projection to `a ⊗ 1`. -/
theorem prodChartRingIso_fstpull (X : Over S) (A : X.left.affineOpens)
    (a : Γ(X.left, A.1)) :
    prodChartRingIso X A
        ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left a) =
      a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) := by
  have hlift_def : ∃ lift : (UA[X,A]).toScheme ⟶ A.1.toScheme,
      lift ≫ A.1.ι = (UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom := by
    refine ⟨IsOpenImmersion.lift A.1.ι ((UA[X,A]).ι ≫ pullback.fst X.hom (PL).hom) ?_,
      IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have hy : (UA[X,A]).ι y ∈ UA[X,A] := by
      have hyr : (UA[X,A]).ι y ∈ Set.range (UA[X,A]).ι := ⟨y, rfl⟩
      rwa [Scheme.Opens.range_ι] at hyr
    exact ⟨⟨_, hy.1⟩, rfl⟩
  obtain ⟨lift, hlift⟩ := hlift_def
  have eUA : (⊤ : (UA[X,A]).toScheme.Opens) ≤ (UA[X,A]).ι ⁻¹ᵁ UA[X,A] := by
    intro x _
    rw [Scheme.Hom.mem_preimage]
    have hyr : (UA[X,A]).ι x ∈ Set.range (UA[X,A]).ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hyr
  have eA : (⊤ : (A.1).toScheme.Opens) ≤ A.1.ι ⁻¹ᵁ A.1 := by
    intro x _
    rw [Scheme.Hom.mem_preimage]
    have hyr : A.1.ι x ∈ Set.range A.1.ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hyr
  have happ : ((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA
        ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left a) =
      lift.appTop ((A.1.ι).appLE A.1 ⊤ eA a) := by
    have h1 := congrArg (fun φ : Γ(X.left, A.1) ⟶ Γ((UA[X,A]).toScheme, ⊤) => φ a)
      (Scheme.Hom.appLE_comp_appLE (UA[X,A]).ι (pullback.fst X.hom (PL).hom)
        A.1 UA[X,A] ⊤ inf_le_left eUA)
    have h2 := congrArg (fun φ : Γ(X.left, A.1) ⟶ Γ((UA[X,A]).toScheme, ⊤) => φ a)
      (Scheme.Hom.appLE_comp_appLE lift A.1.ι A.1 ⊤ ⊤ eA le_top)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, hlift] at h1 h2
    rw [h1, ← h2, Stacks.Smooth.appLE_top_top]
  have hUAeq : UA[X,A] = (UA[X,A]).ι ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have hΓ : ∀ {U V : ((X ⊗ PL).left).Opens} (h : U = V) (w : Γ((X ⊗ PL).left, U)),
      ((X ⊗ PL).left).presheaf.map (eqToHom h.symm).op w =
        (eqToHom (congrArg (fun U => Γ((X ⊗ PL).left, U)) h)).hom w := by
    intro U V h w
    cases h
    simp
  have hmap : ∀ w : Γ((X ⊗ PL).left, UA[X,A]),
      ((UA[X,A]).ι).appLE ((UA[X,A]).ι ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (UA[X,A]).ι ⊤).ge
          ((eqToIso (congrArg (fun U => Γ((X ⊗ PL).left, U)) hUAeq)).hom w) =
        ((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w := by
    intro w
    have heq : (eqToIso (congrArg (fun U => Γ((X ⊗ PL).left, U)) hUAeq)).hom w =
        ((X ⊗ PL).left).presheaf.map (eqToHom hUAeq.symm).op w := (hΓ hUAeq w).symm
    rw [heq]
    have h := congrArg (fun φ : Γ((X ⊗ PL).left, UA[X,A]) ⟶
        Γ((UA[X,A]).toScheme, ⊤) => φ w)
      (Scheme.Hom.map_appLE' (UA[X,A]).ι eUA hUAeq.symm)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  have hiso : ∀ w : Γ((X ⊗ PL).left, UA[X,A]),
      prodChartRingIso X A w = (Scheme.ΓSpecIso (CommRingCat.of
        (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom.hom
        ((prodChartViso X A).inv.appTop
          (((Classical.choose (prodChartIsoExists X A)).hom).appTop
            (((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w))) := by
    intro w
    change (((eqToIso _) ≪≫ (UA[X,A]).ι.appIso ⊤ ≪≫
      Scheme.Γ.mapIso (Classical.choose (prodChartIsoExists X A)).op ≪≫
      (Scheme.Γ.mapIso (prodChartViso X A).op).symm ≪≫
      (Scheme.ΓSpecIso (CommRingCat.of (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))))).hom.hom) w = _
    simp only [Iso.trans_hom, CommRingCat.hom_comp, RingHom.comp_apply,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Scheme.Γ_map, Iso.op_hom, Iso.op_inv,
      Opposite.unop_op, Quiver.Hom.unop_op, Scheme.Hom.appIso_hom']
    rw [hmap]
    have hmor : (Scheme.Γ.mapIso (Classical.choose (prodChartIsoExists X A)).op ≪≫
        (Scheme.Γ.mapIso (prodChartViso X A).op).symm ≪≫
        Scheme.ΓSpecIso (CommRingCat.of
          (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom =
      (Classical.choose (prodChartIsoExists X A)).hom.appTop ≫
        (prodChartViso X A).inv.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of
          (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom := by
      rw [Iso.trans_hom]
      congr 1
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmor)
      (((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    exact h2
  rw [hiso, happ]
  have hnat : ∀ {R1 S1 : Type} [CommRing R1] [CommRing S1] (φ : R1 →+* S1) (r : R1),
      (Spec.map (CommRingCat.ofHom φ)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R1)).inv.hom r) =
        (Scheme.ΓSpecIso (CommRingCat.of S1)).inv.hom (φ r) := by
    intro R1 S1 _ _ φ r
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))) r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h.symm
  have hsec : (A.2.isoSpec.hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(X.left, A.1))).inv.hom a) =
      (A.1.ι).appLE A.1 ⊤ eA a := by
    have hiso2 : A.2.isoSpec.hom = A.1.toSpecΓ := IsAffineOpen.isoSpec_hom A.2
    rw [hiso2, Scheme.Opens.toSpecΓ_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hid : ∀ e : A.1 ≤ (𝟙 X.left) ⁻¹ᵁ A.1,
        Scheme.Hom.appLE (𝟙 X.left) A.1 A.1 e = 𝟙 Γ(X.left, A.1) := by
      intro e
      ext x
      simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Hom.id_app, CommRingCat.hom_id, RingHom.id_apply]
      have hmapid : X.left.presheaf.map (homOfLE e).op =
          𝟙 Γ(X.left, 𝟙 X.left ⁻¹ᵁ A.1) := by
        rw [show (homOfLE e).op = 𝟙 (Opposite.op (𝟙 X.left ⁻¹ᵁ A.1)) from
          Subsingleton.elim _ _]
        exact CategoryTheory.Functor.map_id _ _
      rw [hmapid]
      rfl
    have htop : (A.1.topIso).inv = (A.1.ι).appLE A.1 ⊤ eA := by
      have hle : A.1 ≤ (𝟙 X.left) ⁻¹ᵁ A.1 := by simp
      have hle2 : (⊤ : (A.1.toScheme).Opens) ≤ (A.1.ι ≫ 𝟙 X.left) ⁻¹ᵁ A.1 := by
        simpa using eA
      have h := Stacks.Smooth.appLE_comp_topIso_inv (𝟙 X.left) A.1 hle hle2
      rw [hid] at h
      simp only [Category.id_comp, Category.comp_id] at h
      exact h
    rw [htop]
    congr 1
    change (Scheme.ΓSpecIso Γ(X.left, A.1)).hom.hom
      ((Scheme.ΓSpecIso Γ(X.left, A.1)).inv.hom a) = a
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(X.left, A.1)))) a
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
      RingHom.id_apply] using h2
  have hσ : (prodChartViso X A).hom.appTop.hom
        ((Scheme.ΓSpecIso _).inv.hom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
      (pullback.fst ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)).appTop
        ((A.1.ι).appLE A.1 ⊤ eA a) := by
    have h := congrArg (fun φ : V[X,A] ⟶ Spec (CommRingCat.of Γ(X.left, A.1)) =>
      φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ(X.left, A.1))).inv.hom a))
      (prodChartViso_hom_fst_spec X A)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [hnat] at h
    rw [hsec] at h
    have hIL : ∀ r : Γ(X.left, A.1),
        Algebra.TensorProduct.includeLeftRingHom r = r ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) :=
      fun r => rfl
    rw [hIL] at h
    exact h
  have hEL : (Classical.choose (prodChartIsoExists X A)).hom ≫ lift =
      pullback.fst ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) := by
    apply (cancel_mono A.1.ι).mp
    rw [Category.assoc, hlift, ← Category.assoc,
      Classical.choose_spec (prodChartIsoExists X A), pullback.lift_fst]
  have hσ2 : ((Classical.choose (prodChartIsoExists X A)).hom).appTop
        (lift.appTop ((A.1.ι).appLE A.1 ⊤ eA a)) =
      (pullback.fst ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)).appTop
        ((A.1.ι).appLE A.1 ⊤ eA a) := by
    have h := congrArg (fun φ : V[X,A] ⟶ A.1.toScheme =>
      φ.appTop ((A.1.ι).appLE A.1 ⊤ eA a)) hEL
    rw [Scheme.Hom.comp_appTop] at h
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  rw [hσ2, ← hσ]
  have hinv : (prodChartViso X A).inv.appTop
        ((prodChartViso X A).hom.appTop
          ((Scheme.ΓSpecIso _).inv.hom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))))) =
      (Scheme.ΓSpecIso _).inv.hom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) := by
    have h2 : ((prodChartViso X A).inv ≫ (prodChartViso X A).hom).appTop
        ((Scheme.ΓSpecIso _).inv.hom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
        (Scheme.ΓSpecIso _).inv.hom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) := by
      rw [Iso.inv_hom_id]
      simp
    rw [Scheme.Hom.comp_appTop] at h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    exact h2
  rw [hinv]
  have h3 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of
      (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))))) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
  simpa [CommRingCat.hom_comp, RingHom.comp_apply] using h3

end HodgeAtoms
