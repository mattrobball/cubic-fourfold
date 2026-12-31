module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_sheaf
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_differential
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeConjecture.Mathlib.Algebra.Homology.DerivedCategory.KInjectiveHom
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.flasque_edge
import StacksCore.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]

local notation "Up" => ComplexShape.up ℕ

/-- Integration of Dolbeault type forms against smooth singular cochains, at the
presheaf level. -/
noncomputable def dolbeaultIntegrationPresheafMap (a b : ℕ) :
    dolbeaultFormsPresheaf (E := Fin d → ℂ) Y a b ⋙
        forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0} ⟶
      smoothCochainPresheaf (d := d) (Y := Y) (a + b) where
  app U :=
    AddCommGrpCat.ofHom
      { toFun := fun (s : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
              (Fin d → ℂ) ↥U.unop).typeForms (F := ℂ) a b)) =>
          (TauCeti.integrationCochain (R := ℂ) s.val.val).hom
        map_zero' := by
          ext c
          show (TauCeti.integrationCochain (R := ℂ)
            ((0 : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
              ↥U.unop).typeForms (F := ℂ) a b)).val.val)).hom c = 0
          rw [show ((0 : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
                (Fin d → ℂ) ↥U.unop).typeForms (F := ℂ) a b)).val.val) = 0 from by simp,
            TauCeti.integrationCochain_zero]
          simp
        map_add' := by
          intro s t
          ext c
          have hadd : ∀ (s' t' : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
                (Fin d → ℂ) ↥U.unop).typeForms (F := ℂ) a b)),
              (TauCeti.integrationCochain (R := ℂ) ((s' + t').val.val)).hom c =
                (TauCeti.integrationCochain (R := ℂ) s'.val.val).hom c +
                (TauCeti.integrationCochain (R := ℂ) t'.val.val).hom c := by
            intro s' t'
            rw [show ((s' + t').val.val) = s'.val.val + t'.val.val from by simp,
              TauCeti.integrationCochain_add (s'.val.isSmoothForm.of_le (by simp))
                (t'.val.isSmoothForm.of_le (by simp))]
            simp
          exact hadd s t }
  naturality := by
    intro U V i
    ext s c
    have hi : i = (homOfLE i.unop.le).op := Subsingleton.elim _ _
    rw [hi]
    show (TauCeti.integrationCochain (R := ℂ)
        (((dolbeaultFormsPresheaf (E := Fin d → ℂ) Y a b).map
          (homOfLE i.unop.le).op).hom s).val.val).hom c =
      (TauCeti.integrationCochain (R := ℂ) s.val.val).hom
        (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
            (Opens.inclusion i.unop.le)
            (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le))
          (ModuleCat.of ℂ ℂ)).f (a + b)).hom c)
    rw [TauCeti.integrationCochain_chainComplexMap_apply]
    congr 1
    have hform : (((dolbeaultFormsPresheaf (E := Fin d → ℂ) Y a b).map
        (homOfLE i.unop.le).op).hom s).val.val =
        TauCeti.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (Opens.inclusion i.unop.le) s.val.val := by
      have h1 : ((dolbeaultFormsPresheaf (E := Fin d → ℂ) Y a b).map
          (homOfLE i.unop.le).op).hom s =
          TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
            (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le)
            (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := Fin d → ℂ)
              i.unop.le) a b s := rfl
      exact (congrArg (fun φ : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
          (Fin d → ℂ) ↥V.unop).typeForms (F := ℂ) a b) => φ.val.val) h1).trans
        ((congrArg Subtype.val (TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := Fin d → ℂ)
            i.unop.le) a b s)).trans (TauCeti.SmoothForm.coe_mpullback _ _ _))
    exact congrArg (fun ψ => ModuleCat.Hom.hom (TauCeti.integrationCochain (R := ℂ) ψ)) hform

/-- The integration component for one Dolbeault summand of a bicomplex `K` whose terms
are the Dolbeault sheaves. -/
noncomputable def dolbeaultIntegrationComponent
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (b a : ℕ) :
    (K.X b).X a ⟶ (smoothCochainSheafComplexNat (d := d) (Y := Y)).X (a + b) :=
  eqToHom (hObj a b) ≫ (⟨dolbeaultIntegrationPresheafMap (d := d) (Y := Y) a b ≫
    (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat).unit.app _⟩ :
    (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b) ⟶
      (smoothCochainSheafComplexNat (d := d) (Y := Y)).X (a + b))

/-- On sections over an open `U`, the integration component is sheafification of the
integration cochain of the transported form. -/
theorem dolbeaultIntegrationComponent_app
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (b a : ℕ) (U : Opens Y) (s : ((K.X b).X a).obj.obj (Opposite.op U)) :
    ((dolbeaultIntegrationComponent K hObj b a).hom.app (Opposite.op U)) s =
      ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) (a + b))).app
        (Opposite.op U)
        ((TauCeti.integrationCochain (R := ℂ)
          (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
            ↥(F'.obj.obj (Opposite.op U))) (hObj a b)) s).val.val).hom) := by
  have hcastEq : ∀ {G H : TopCat.Sheaf AddCommGrpCat (TopCat.of Y)} (h : G = H)
      (s : ↥(G.obj.obj (Opposite.op U))),
      (eqToHom h).hom.app (Opposite.op U) s =
        cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
          ↥(F'.obj.obj (Opposite.op U))) h) s := by
    intro G H h s
    subst h
    rfl
  show (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
        AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) (a + b))).app
      (Opposite.op U))
    ((dolbeaultIntegrationPresheafMap (d := d) (Y := Y) a b).app (Opposite.op U)
      ((eqToHom (hObj a b)).hom.app (Opposite.op U) s)) = _
  rw [hcastEq]
  rfl

/-- The integration components intertwine the total differential with the smooth
singular coboundary (Stokes' theorem on each open). -/
theorem dolbeaultIntegrationComponent_d
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b)))
    (b a : ℕ) :
    dolbeaultIntegrationComponent K hObj b a ≫
        (smoothCochainSheafComplexNat (d := d) (Y := Y)).d (a + b) (a + b + 1) =
      (K.d b (b + 1)).f a ≫ dolbeaultIntegrationComponent K hObj (b + 1) a ≫
        eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + (b + 1) = a + b + 1 by omega)) +
        ((-1 : ℤˣ) ^ b) • ((K.X b).d a (a + 1) ≫
          dolbeaultIntegrationComponent K hObj b (a + 1) ≫
          eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
            (show a + 1 + b = a + b + 1 by omega))) := by
  apply CategoryTheory.Sheaf.hom_ext
  ext ⟨U⟩ s
  set ψ : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
      ↥U).typeForms (F := ℂ) a b) :=
    cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
      ↥(F'.obj.obj (Opposite.op U))) (hObj a b)) s with hψdef
  have hAppOfHEq : ∀ {A A' B B' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y)} (hA : A = A')
      (hB : B = B') (f : A ⟶ B) (g : A' ⟶ B') (hfg : HEq f g)
      (s : ↥(A.obj.obj (Opposite.op U))) (t : ↥(A'.obj.obj (Opposite.op U))),
      t = cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op U))) hA) s →
      f.hom.app (Opposite.op U) s =
        cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
          ↥(F'.obj.obj (Opposite.op U))) hB).symm (g.hom.app (Opposite.op U) t) := by
    intro A A' B B' hA hB f g hfg s t ht
    subst hA
    subst hB
    rw [ht, eq_of_heq hfg]
    rfl
  have hcastCast : ∀ {α : Type} (h : α = α) (x : α), cast h x = x := by
    intro α h x
    cases h
    rfl
  have hcastUnit : ∀ {m m' : ℕ} (h : m = m')
      (τ : ↥((smoothCochainPresheaf (d := d) (Y := Y) m).obj (Opposite.op U))),
      (eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X h)).hom.app
          (Opposite.op U)
        (((CategoryTheory.sheafificationAdjunction
            (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
          (smoothCochainPresheaf (d := d) (Y := Y) m)).app (Opposite.op U) τ) =
      ((CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := d) (Y := Y) m')).app (Opposite.op U)
        (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) τ) := by
    intro m m' h τ
    subst h
    rfl
  have hcastDual : ∀ {m m' : ℕ} (h : m = m')
      (τ : ↥((smoothCochainPresheaf (d := d) (Y := Y) m).obj (Opposite.op U)))
      (c : smoothOpenChains (d := d) (.op U) m'),
      (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) τ) c =
        τ (cast (congrArg (fun n => ↥(smoothOpenChains (d := d) (.op U) n)) h.symm) c) := by
    intro m m' h τ c
    subst h
    rfl
  have hIntCast : ∀ {k k' : ℕ} (h : k = k')
      (φ : TauCeti.RoughForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ k')
      (σ : smoothOpenSimplex (d := d) (.op U) k),
      (TauCeti.integrationCochain (R := ℂ) φ).hom
          (cast (congrArg (fun n => ↥(smoothOpenChains (d := d) (.op U) n)) h)
            (smoothSingularChainOfSimplex (d := d) (.op U) k σ)) =
        (TauCeti.integrationCochain (R := ℂ)
          (cast (congrArg (fun n => TauCeti.RoughForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) h.symm)
            φ)).hom (smoothSingularChainOfSimplex (d := d) (.op U) k σ) := by
    intro k k' h φ σ
    subst h
    rfl
  -- The transported vertical differential is `∂̄ψ`.
  have hcast1 : cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op U))) (hObj a (b + 1)))
        (((K.d b (b + 1)).f a).hom.app (Opposite.op U) s) =
      ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1)).hom.app (Opposite.op U) ψ := by
    rw [hAppOfHEq (hObj a b) (hObj a (b + 1)) _ _ (hVertical a b) s ψ rfl, cast_cast]
    exact hcastCast _ _
  have hdelBarVal : ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
        ↥U).delBarType (F := ℂ) a b ψ).val.val =
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar ψ.val).val :=
    congrArg Subtype.val ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).coe_delBarType a b ψ)
  have hRHS1form : ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1)).hom.app
        (Opposite.op U) ψ =
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBarType
        (F := ℂ) a b ψ := by
    rw [dolbeaultSheafComplex_d]
    rfl
  -- The transported horizontal differential is `∂ψ`.
  have hcast2 : cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op U))) (hObj (a + 1) b))
        (((K.X b).d a (a + 1)).hom.app (Opposite.op U) s) =
      ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b).hom.app
        (Opposite.op U) ψ := by
    rw [hAppOfHEq (hObj a b) (hObj (a + 1) b) _ _ (hHorizontal a b) s ψ rfl, cast_cast]
    exact hcastCast _ _
  have hhorizApp : (dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b).hom.app
        (Opposite.op U) ψ =
      dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y U a b ψ := by
    rw [eq_of_heq (dolbeaultSheafHorizontalDifferential_app (E := Fin d → ℂ) Y U a b)]
    rfl
  have hform2 : (TauCeti.integrationCochain (R := ℂ)
        (((-1 : ℤ) ^ b • dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y U a b ψ).val.val)).hom =
      (((-1 : ℤ) ^ b) • (TauCeti.integrationCochain (R := ℂ)
        (LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
            ψ.val)).val).hom) := by
    have harg : (((-1 : ℤ) ^ b) • dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y U a b ψ).val.val =
        ((((-1 : ℤ) ^ b : ℤ) : ℝ)) • (LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
            ψ.val)).val := by
      have h1 : (((-1 : ℤ) ^ b) • dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y U a b ψ).val.val =
          ((-1 : ℤ) ^ b) • (dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y U a b ψ).val.val := by
        simp
      rw [h1, congrArg Subtype.val (dolbeaultHorizontalOnOpen_apply Y U a b ψ),
        Int.cast_smul_eq_zsmul ℝ]
    rw [harg, TauCeti.integrationCochain_smul]
    exact Int.cast_smul_eq_zsmul ℝ _ _
  -- The presheaf-level Stokes identity.
  haveI : IsManifold 𝓘(ℝ, Fin d → ℂ) 2 ↥U := inferInstance
  haveI : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 ↥U := inferInstance
  have hmext : TauCeti.mextDeriv ψ.val.val =
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
        ψ.val).val +
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
        ψ.val).val := by
    have h := congrArg Subtype.val
      (TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold
        ψ.val)
    rw [show (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
          ψ.val +
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
          ψ.val).val) =
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
          ψ.val).val +
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
          ψ.val).val from by simp] at h
    rw [TauCeti.mextDerivₗ_apply] at h
    exact h
  have hcochain : (smoothCochainCoboundary (d := d) (Y := Y) (a + b)).app (Opposite.op U)
        (TauCeti.integrationCochain (R := ℂ) ψ.val.val).hom =
      cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) (show a + (b + 1) = a + b + 1 by omega))
        (TauCeti.integrationCochain (R := ℂ)
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
            ψ.val).val).hom +
      cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) (show a + 1 + b = a + b + 1 by omega))
        ((TauCeti.integrationCochain (R := ℂ)
          (LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
            ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
              ψ.val)).val).hom) := by
    apply (smoothSingularCochainEquivSimplexFunction (d := d) (.op U) (a + b + 1)).injective
    ext σ
    simp only [smoothSingularCochainEquivSimplexFunction_apply]
    show (TauCeti.integrationCochain (R := ℂ) ψ.val.val).hom
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) ↥U : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d (a + b + 1) (a + b)
          (smoothSingularChainOfSimplex (d := d) (.op U) (a + b + 1) σ)) =
      (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
            (Opposite.op U))) (show a + (b + 1) = a + b + 1 by omega))
          (TauCeti.integrationCochain (R := ℂ)
            ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
              ψ.val).val).hom) (smoothSingularChainOfSimplex (d := d) (.op U) (a + b + 1) σ) +
        (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
            (Opposite.op U))) (show a + 1 + b = a + b + 1 by omega))
          ((TauCeti.integrationCochain (R := ℂ)
            (LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
              ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
                ψ.val)).val).hom)) (smoothSingularChainOfSimplex (d := d) (.op U) (a + b + 1) σ)
    rw [hcastDual, hcastDual] <;> try omega
    have hcastVal : ∀ {m m' : ℕ} (h : m = m')
        (φ : TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ m),
        ((LinearEquiv.cast (R := ℝ)
          (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) h) φ).val =
          cast (congrArg (fun n => TauCeti.RoughForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) h) φ.val := by
      intro m m' h φ
      subst h
      rfl
    have hcastDel : cast (congrArg (fun n => TauCeti.RoughForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n)
          (show a + 1 + b = a + b + 1 by omega))
        ((LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
            ψ.val)).val) =
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
          ψ.val).val := by
      have h1 : ((LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
            ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
              ψ.val)).val) =
          cast (congrArg (fun n => TauCeti.RoughForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n)
            (Nat.add_right_comm a b 1))
            (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
              ψ.val).val) := hcastVal _ _
      rw [h1, cast_cast]
      exact hcastCast _ _
    have hStokes : (TauCeti.integrationCochain (R := ℂ) ψ.val.val).hom
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) ↥U : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d (a + b + 1) (a + b)
          (smoothSingularChainOfSimplex (d := d) (.op U) (a + b + 1) σ)) =
        (TauCeti.integrationCochain (R := ℂ) (TauCeti.mextDeriv ψ.val.val)).hom
          (smoothSingularChainOfSimplex (d := d) (.op U) (a + b + 1) σ) :=
      ConcreteCategory.congr_hom
        (TauCeti.d_comp_integrationCochain (φ := ψ.val.val)
          (ψ.val.isSmoothForm.of_le (m := 1) (by simp))) _
    rw [hStokes, hmext,
      TauCeti.integrationCochain_add
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
          ψ.val).isSmoothForm.of_le (by simp))
        (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
          ψ.val).isSmoothForm.of_le (by simp))]
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [hIntCast (show a + b + 1 = a + (b + 1) by omega)
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
          ψ.val).val σ,
      hIntCast (show a + b + 1 = a + 1 + b by omega)
        ((LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
            ψ.val)).val) σ,
      hcastDel,
      eq_of_heq (cast_heq _ (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (Fin d → ℂ) ↥U).delBar ψ.val).val))]
    exact add_comm _ _
  -- Assemble at the sheaf level.
  have hLHS : ((dolbeaultIntegrationComponent K hObj b a ≫
        (smoothCochainSheafComplexNat (d := d) (Y := Y)).d (a + b) (a + b + 1)).hom.app
        (Opposite.op U)) s =
      (((CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := d) (Y := Y) (a + b + 1))).app (Opposite.op U))
        ((smoothCochainCoboundary (d := d) (Y := Y) (a + b)).app (Opposite.op U)
          (TauCeti.integrationCochain (R := ℂ) ψ.val.val).hom) := by
    show ((smoothCochainSheafComplexNat (d := d) (Y := Y)).d (a + b) (a + b + 1)).hom.app
        (Opposite.op U)
        ((dolbeaultIntegrationComponent K hObj b a).hom.app (Opposite.op U) s) = _
    rw [dolbeaultIntegrationComponent_app,
      show ((cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
          ↥(F'.obj.obj (Opposite.op U))) (hObj a b)) s).val.val) = ψ.val.val from
        congrArg (fun φ => φ.val.val) hψdef.symm,
      smoothCochainSheafComplexNat_d]
    exact (ConcreteCategory.congr_hom (congr_app
      ((CategoryTheory.sheafificationAdjunction
        (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.naturality
        (smoothCochainCoboundary (d := d) (Y := Y) (a + b))) (Opposite.op U)) _).symm
  have hRHS1 : (((K.d b (b + 1)).f a ≫ dolbeaultIntegrationComponent K hObj (b + 1) a ≫
        eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + (b + 1) = a + b + 1 by omega))).hom.app (Opposite.op U)) s =
      (((CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := d) (Y := Y) (a + b + 1))).app (Opposite.op U))
        (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
            (Opposite.op U))) (show a + (b + 1) = a + b + 1 by omega))
          (TauCeti.integrationCochain (R := ℂ)
            ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).delBar
              ψ.val).val).hom) := by
    show (eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + (b + 1) = a + b + 1 by omega))).hom.app (Opposite.op U)
        ((dolbeaultIntegrationComponent K hObj (b + 1) a).hom.app (Opposite.op U)
          (((K.d b (b + 1)).f a).hom.app (Opposite.op U) s)) = _
    rw [dolbeaultIntegrationComponent_app, hcast1, hRHS1form, hdelBarVal, hcastUnit]
    omega
  have hRHS2 : ((((-1 : ℤˣ) ^ b) • ((K.X b).d a (a + 1) ≫
        dolbeaultIntegrationComponent K hObj b (a + 1) ≫
        eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + 1 + b = a + b + 1 by omega)))).hom.app (Opposite.op U)) s =
      ((-1 : ℤˣ) ^ b) • (((CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := d) (Y := Y) (a + b + 1))).app (Opposite.op U))
        (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
            (Opposite.op U))) (show a + 1 + b = a + b + 1 by omega))
          (((-1 : ℤ) ^ b) • (TauCeti.integrationCochain (R := ℂ)
            (LinearEquiv.cast (R := ℝ) (M := fun n => TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥U ℂ n) (Nat.add_right_comm a b 1)
              ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) ↥U).del
                ψ.val)).val).hom)) := by
    show ((-1 : ℤˣ) ^ b) • ((eqToHom (congrArg
          (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + 1 + b = a + b + 1 by omega))).hom.app (Opposite.op U)
        ((dolbeaultIntegrationComponent K hObj b (a + 1)).hom.app (Opposite.op U)
          (((K.X b).d a (a + 1)).hom.app (Opposite.op U) s))) = _
    rw [dolbeaultIntegrationComponent_app, hcast2]
    have hsmulApp : (((-1 : ℤ) ^ b •
        dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b).hom.app
        (Opposite.op U)) ψ =
        ((-1 : ℤ) ^ b) • ((dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b).hom.app
          (Opposite.op U) ψ) := rfl
    rw [hsmulApp, hhorizApp, hcastUnit]
    exact congrArg (fun τ => ((-1 : ℤˣ) ^ b) • (((CategoryTheory.sheafificationAdjunction
        (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
      (smoothCochainPresheaf (d := d) (Y := Y) (a + b + 1))).app (Opposite.op U))
      (cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
        (Opposite.op U))) (show a + 1 + b = a + b + 1 by omega)) τ)) hform2
    omega
  have hcastAdd : ∀ {m m' : ℕ} (h : m = m')
      (τ₁ τ₂ : ↥((smoothCochainPresheaf (d := d) (Y := Y) m).obj (Opposite.op U))),
      cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) (τ₁ + τ₂) =
        cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) τ₁ +
        cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) τ₂ := by
    intro m m' h τ₁ τ₂
    subst h
    rfl
  have hcastSmul : ∀ {m m' : ℕ} (h : m = m') (c : ℤ)
      (τ : ↥((smoothCochainPresheaf (d := d) (Y := Y) m).obj (Opposite.op U))),
      cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) (c • τ) =
        c • cast (congrArg (fun n => ↥((smoothCochainPresheaf (d := d) (Y := Y) n).obj
          (Opposite.op U))) h) τ := by
    intro m m' h c τ
    subst h
    rfl
  show ((dolbeaultIntegrationComponent K hObj b a ≫
        (smoothCochainSheafComplexNat (d := d) (Y := Y)).d (a + b) (a + b + 1)).hom.app
        (Opposite.op U)) s =
      (((K.d b (b + 1)).f a ≫ dolbeaultIntegrationComponent K hObj (b + 1) a ≫
          eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
            (show a + (b + 1) = a + b + 1 by omega))).hom.app (Opposite.op U)) s +
        ((((-1 : ℤˣ) ^ b) • ((K.X b).d a (a + 1) ≫
          dolbeaultIntegrationComponent K hObj b (a + 1) ≫
          eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
            (show a + 1 + b = a + b + 1 by omega)))).hom.app (Opposite.op U)) s
  rw [hLHS, hRHS1, hRHS2, hcochain]
  simp only [map_add, map_zsmul, hcastAdd, hcastSmul, Units.smul_def, smul_smul, ← mul_pow,
    neg_mul_neg, one_pow, one_smul] <;>
    rw [hcastSmul, map_zsmul, Units.val_pow_eq_pow_val, smul_smul, ← mul_pow] <;> norm_num [neg_mul_neg] <;> omega

/-- Integration from the total complex of a Dolbeault bicomplex to the sheafified
smooth singular cochain complex, in nonnegative degrees. -/
noncomputable def dolbeaultTotalIntegrationNat
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b))) :
    K.total Up ⟶ smoothCochainSheafComplexNat (d := d) (Y := Y) where
  f n := K.totalDesc (fun b a h => dolbeaultIntegrationComponent K hObj b a ≫
    eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
      (show a + b = n by rw [Nat.add_comm]; exact h)))
  comm' := by
    intro i j hij
    obtain rfl := hij
    have hTotalDiff : ∀ (b a : ℕ), K.ιTotal Up b a (b + a) rfl ≫ (K.total Up).d (b + a)
          (b + a + 1) =
        (K.d b (b + 1)).f a ≫ K.ιTotal Up (b + 1) a (b + a + 1) (by dsimp; omega) +
          ((-1 : ℤˣ) ^ b) • ((K.X b).d a (a + 1) ≫
            K.ιTotal Up b (a + 1) (b + a + 1) (by dsimp; omega)) := by
      intro b a
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
        HomologicalComplex₂.ι_D₂,
        HomologicalComplex₂.d₁_eq K _ (ComplexShape.up_mk b (b + 1) rfl) a (b + a + 1)
          (by dsimp; omega),
        HomologicalComplex₂.d₂_eq K _ b (ComplexShape.up_mk a (a + 1) rfl) (b + a + 1)
          (by dsimp; omega)]
      simp [ComplexShape.ε₁, ComplexShape.ε₂, ComplexShape.ε_up_ℕ]
    have hEqD : ∀ {m m' k k' : ℕ} (h : m = m') (hk : k = k'),
        eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X h) ≫
          (smoothCochainSheafComplexNat (d := d) (Y := Y)).d m' k' =
        (smoothCochainSheafComplexNat (d := d) (Y := Y)).d m k ≫
          eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X hk) := by
      intro m m' k k' h hk
      subst h
      subst hk
      simp
    apply HomologicalComplex₂.total.hom_ext
    intro b a h
    obtain rfl : i = b + a := h.symm
    rw [← Category.assoc, ← Category.assoc, hTotalDiff b a, HomologicalComplex₂.ι_totalDesc]
    simp only [Category.assoc, Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, HomologicalComplex₂.ι_totalDesc, HomologicalComplex.eqToHom_comp_d,
      dolbeaultIntegrationComponent_d, eqToHom_trans]
    rw [hEqD, ← Category.assoc, dolbeaultIntegrationComponent_d]
    simp [Preadditive.add_comp, Category.assoc, eqToHom_trans, Units.smul_def,
      Preadditive.zsmul_comp]
    omega
    omega
    omega
    omega

/-- Integration from the total complex of a Dolbeault bicomplex to the integer-indexed
sheafified smooth singular cochain complex. -/
noncomputable def dolbeaultTotalIntegrationInt
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b))) :
    (K.total Up).extend ComplexShape.embeddingUpNat ⟶
      smoothCochainSheafComplexInt (d := d) (Y := Y) :=
  HomologicalComplex.extendMap (dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal)
    ComplexShape.embeddingUpNat

/-- The components of the integer-indexed integration map. -/
theorem dolbeaultTotalIntegrationInt_f
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b)))
    (n : ℕ) :
    (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal).f (n : ℤ) =
      (HomologicalComplex.extendXIso (K.total Up) ComplexShape.embeddingUpNat
        (i := n) (ComplexShape.embeddingUpNat_f n)).hom ≫
        (dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal).f n ≫
        (HomologicalComplex.extendXIso (smoothCochainSheafComplexNat (d := d) (Y := Y))
          ComplexShape.embeddingUpNat (i := n) (ComplexShape.embeddingUpNat_f n)).inv :=
  HomologicalComplex.extendMap_f _ _ _

/-- On each summand, the total integration map is the integration component. -/
theorem ι_dolbeaultTotalIntegrationNat_f
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b)))
    (b a n : ℕ) (h : b + a = n) :
    K.ιTotal Up b a n h ≫
        (dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal).f n =
      dolbeaultIntegrationComponent K hObj b a ≫
        eqToHom (congrArg (smoothCochainSheafComplexNat (d := d) (Y := Y)).X
          (show a + b = n by rw [Nat.add_comm]; exact h)) := by
  rw [dolbeaultTotalIntegrationNat.eq_def]
  exact K.ι_totalDesc _ _ _ _

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsIntegral X.left] [Smooth X.hom]
  [IsProjective X.hom]

/-- The flasque global-sections equiv sends the Hom-complex class of a cocycle,
transported to hypercohomology, to the corresponding global-sections homology class. -/
theorem hypercohomologyAddEquivGlobalSections_toSmallShiftedHom
    (B : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (NB : ℤ) [B.IsStrictlyGE NB]
    (hB : ∀ q, (B.X q).IsFlasque) (n : ℤ)
    (w : CochainComplex.HomComplex.Cocycle
      (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n) :
    AlgebraicGeometry.ComplexPoint.hypercohomologyAddEquivGlobalSections X B NB hB n
        ((Localization.SmallShiftedHom.precompEquiv
          (constantIntegerSheafComplexIntIsoSingle X).hom
          ((HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance))
          (CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom
            (CochainComplex.HomComplex.CohomologyClass.mk w))) =
      (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
          (TopCat.of (ComplexPoint X)) B) n).addCommGroupIsoToAddEquiv
        ((CochainComplex.HomComplex.homologyAddEquiv
          (TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))) B n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk w)) := by
  rw [cocycleClass_precompEquiv_toSmallShiftedHom]
  exact hypercohomologyAddEquivGlobalSections_cocycleClass X B NB hB n w

set_option backward.isDefEq.respectTransparency false in
/-- The total Dolbeault integration map composed with the total coaugmentation and the
constant-to-holomorphic-de-Rham comparison is the smooth singular augmentation: in
degree zero this is the chart computation that integration of a constant zero-form over
a point is the constant. -/
theorem dolbeaultTotalIntegrationInt_comp_constantsToHolomorphicDeRham
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom] [IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) ∞ (ComplexPoint X)]
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a b)))
    (η : holomorphicDeRhamComplex X (TopologicalSpace.dim X.left) ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
    (α : ∀ a, holomorphicDeRhamSheaf X (TopologicalSpace.dim X.left) a ⟶
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).X 0))
    (hAt : ∀ a, HEq (η.f a) (α a))
    (hChart : ∀ a (U : Opens (TopCat.of (ComplexPoint X))) (z : U)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op U)) a)
      (y : Fin (TopologicalSpace.dim X.left) → ℂ), y ∈ chartSectionDomain X (TopologicalSpace.dim X.left) (Opposite.op U) z.val →
      y ∈ (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) z).target →
        let s := ((holomorphicDeRhamSheafificationUnit X (TopologicalSpace.dim X.left)).f a).app (Opposite.op U)
          (Submodule.Quotient.mk θ)
        TauCeti.RoughForm.inChartAt (((α a).hom.app (Opposite.op U) s).val.val) z y =
          (chartEvaluation X (TopologicalSpace.dim X.left) (Opposite.op U) z.val a θ y).restrictScalars ℝ) :
    constantsToHolomorphicDeRhamComplexInt X ≫
        HomologicalComplex.extendMap (K.totalCoaugmentation η hη) ComplexShape.embeddingUpNat ≫
        dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal =
      constantsToSmoothCochainSheafComplexInt (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
  have hNat : constantsToHolomorphicDeRhamComplex X (TopologicalSpace.dim X.left) ≫ K.totalCoaugmentation η hη ≫
      dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal =
      constantsToSmoothCochainSheafComplexNat (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    rw [CochainComplex.fromSingle₀Equiv_apply_coe,
      CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, HomologicalComplex₂.totalCoaugmentation_f]
    rw [show (constantsToHolomorphicDeRhamComplex X (TopologicalSpace.dim X.left)).f 0 =
        constantsToHolomorphicDeRhamZeroSheaf X (TopologicalSpace.dim X.left) from
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _]
    rw [show (constantsToSmoothCochainSheafComplexNat (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).f 0 =
        constantsToSmoothCochainZeroSheaf (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) from
      constantsToSmoothCochainSheafComplexNat_f_zero (d := TopologicalSpace.dim X.left)
        (Y := ComplexPoint X)]
    -- Transport of `HEq` morphism identities along object equalities.
    have hEqOfHEq : ∀ {A A' B B' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
        (hA : A = A') (hB : B = B') (f : A ⟶ B) (g : A' ⟶ B'), HEq f g →
        f = eqToHom hA ≫ g ≫ eqToHom hB.symm := by
      intro A A' B B' hA hB f g hfg
      subst hA
      subst hB
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact eq_of_heq hfg
    have hη0 : η.f 0 = eqToHom (rfl : (holomorphicDeRhamComplex X
        (TopologicalSpace.dim X.left)).X 0 =
        holomorphicDeRhamSheaf X (TopologicalSpace.dim X.left) 0) ≫ α 0 ≫
        eqToHom (hObj 0 0).symm :=
      hEqOfHEq (A := (holomorphicDeRhamComplex X (TopologicalSpace.dim X.left)).X 0)
        (A' := holomorphicDeRhamSheaf X (TopologicalSpace.dim X.left) 0) rfl (hObj 0 0) (η.f 0) (α 0) (hAt 0)
    have hcastEq : ∀ {F G : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
        (h : F = G) (U : TopologicalSpace.Opens (ComplexPoint X))
        (s : ↥(F.obj.obj (Opposite.op U))),
        (eqToHom h).hom.app (Opposite.op U) s =
          cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) =>
            ↥(F'.obj.obj (Opposite.op U))) h) s := by
      intro F G h U s
      subst h
      rfl
    -- Equality of sheaf maps out of the sheafified constant presheaf, by the adjunction.
    apply Equiv.injective ((CategoryTheory.sheafificationAdjunction
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).homEquiv
      𝓒ᵖ(TopCat.of (ComplexPoint X); ℂ)
      ((smoothCochainSheafComplexNat (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).X 0))
    simp only [CategoryTheory.Adjunction.homEquiv_apply, Functor.map_comp]
    rw [hη0]
    simp only [Functor.map_comp, Functor.map_id, ← eqToHom_map, eqToHom_refl,
      Category.id_comp]
    have hz : constantsToHolomorphicDeRhamZeroSheaf X (TopologicalSpace.dim X.left) =
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          (constantsToHolomorphicDeRhamZero X (TopologicalSpace.dim X.left)) := rfl
    have hz2 : constantsToSmoothCochainZeroSheaf (d := TopologicalSpace.dim X.left)
          (Y := ComplexPoint X) =
        (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          (constantsToSmoothCochainZero (d := TopologicalSpace.dim X.left)
            (Y := ComplexPoint X)) :=
      constantsToSmoothCochainZeroSheaf_eq (d := TopologicalSpace.dim X.left)
        (Y := ComplexPoint X)
    rw [hz, hz2]
    have hnat1 : (CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.app
          𝓒ᵖ(TopCat.of (ComplexPoint X); ℂ) ≫
        (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
            AddCommGrpCat).map
            (constantsToHolomorphicDeRhamZero X (TopologicalSpace.dim X.left))) =
      constantsToHolomorphicDeRhamZero X (TopologicalSpace.dim X.left) ≫
        (CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.app
          (holomorphicDeRhamPresheaf X (TopologicalSpace.dim X.left) 0) := by
      have h := (CategoryTheory.sheafificationAdjunction
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.naturality
        (constantsToHolomorphicDeRhamZero X (TopologicalSpace.dim X.left))
      simpa using h
    have hnat2 : (CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.app
          𝓒ᵖ(TopCat.of (ComplexPoint X); ℂ) ≫
        (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
          AddCommGrpCat).map
          ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
            AddCommGrpCat).map
            (constantsToSmoothCochainZero (d := TopologicalSpace.dim X.left)
              (Y := ComplexPoint X))) =
      constantsToSmoothCochainZero (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) ≫
        (CategoryTheory.sheafificationAdjunction
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.app
          (smoothCochainPresheaf (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) 0) := by
      have h := (CategoryTheory.sheafificationAdjunction
        (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).unit.naturality
        (constantsToSmoothCochainZero (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))
      simpa using h
    simp only [← Category.assoc]
    rw [hnat1, hnat2]
    simp only [Functor.id_map]
    -- The presheaf-level computation on sections over an open.
    ext U r
    change ℂ at r
    have hcomp0 : K.ιTotal Up 0 0 0 (zero_add 0) ≫
        (dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal).f 0 =
        dolbeaultIntegrationComponent K hObj 0 0 := by
      change K.ιTotal Up 0 0 0 (zero_add 0) ≫
        K.totalDesc (fun b a h => dolbeaultIntegrationComponent K hObj b a ≫
          eqToHom (congrArg (smoothCochainSheafComplexNat
            (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).X
            (show a + b = 0 by rw [Nat.add_comm]; exact h))) = _
      rw [HomologicalComplex₂.ι_totalDesc]
      simp
    rw [(presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
      AddCommGrpCat).map_id]
    simp only [NatTrans.comp_app, CategoryTheory.sheafToPresheaf,
      CategoryTheory.ObjectProperty.ι_map, Category.id_comp, Category.comp_id]
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      ← AddCommGrpCat.hom_comp, ← NatTrans.comp_app,
      show (K.ιTotal Up 0 0 0 (zero_add 0)).hom ≫
          ((dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal).f 0).hom =
        (dolbeaultIntegrationComponent K hObj 0 0).hom from
        congrArg (fun f => f.hom) hcomp0]
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    induction U using Opposite.recOn
    rename_i V
    change (dolbeaultIntegrationComponent K hObj 0 0).hom.app (Opposite.op V) _ = _
    rw [dolbeaultIntegrationComponent_app]
    congr 1
    have hid := TopCat.Sheaf.id_app AddCommGrpCat (TopCat.of (ComplexPoint X))
      ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        AddCommGrpCat).obj
        (holomorphicDeRhamPresheaf X (TopologicalSpace.dim X.left) 0))
      (Opposite.op V)
    rw [hid]
    rw [show AddCommGrpCat.Hom.hom
        (𝟙 (((presheafToSheaf
          (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) AddCommGrpCat).obj
          (holomorphicDeRhamPresheaf X (TopologicalSpace.dim X.left) 0)).obj.obj
          (Opposite.op V))) = AddMonoidHom.id _ from AddCommGrpCat.hom_id]
    simp only [AddMonoidHom.id_apply]
    rw [show (constantsToHolomorphicDeRhamZero X
          (TopologicalSpace.dim X.left)).app (Opposite.op V) =
        AddCommGrpCat.ofHom (holomorphicFormOfConstant X
          (TopologicalSpace.dim X.left) (Opposite.op V)).toAddMonoidHom from rfl,
      AddCommGrpCat.hom_ofHom]
    simp only [LinearMap.toAddMonoidHom_coe, holomorphicFormOfConstant.eq_def,
      LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [show (AddCommGrpCat.Hom.hom ((constantsToSmoothCochainZero
          (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)).app
          (Opposite.op V))) r =
        constantSmoothZeroCochain (d := TopologicalSpace.dim X.left)
          (Opposite.op V) r from
      constantsToSmoothCochainZero_app_apply (d := TopologicalSpace.dim X.left)
        (Y := ComplexPoint X) (Opposite.op V) r]
    change ModuleCat.Hom.hom (TauCeti.integrationCochain (R := ℂ)
      (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) =>
        ↥(F'.obj.obj (Opposite.op V))) (hObj 0 0))
        ((AddCommGrpCat.Hom.hom ((eqToHom (hObj 0 0).symm).hom.app (Opposite.op V)))
          ((AddCommGrpCat.Hom.hom ((α 0).hom.app (Opposite.op V)))
            ((AddCommGrpCat.Hom.hom
              (((holomorphicDeRhamSheafificationUnit X
                (TopologicalSpace.dim X.left)).f 0).app (Opposite.op V)))
              (Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ
                (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left)
                  (Opposite.op V)) r)))))).val.val) =
      ModuleCat.Hom.hom (ModuleCat.ofHom (constantSmoothZeroCochain
        (d := TopologicalSpace.dim X.left) (Opposite.op V) r))
    apply ModuleCat.hom_ext_iff.mp
    apply SSet.chainComplex_hom_ext
    intro σ0
    simp only [Opposite.unop_op] at σ0
    set αsecI : ↥(((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ)
          (ComplexPoint X) 0).X 0)).obj.obj (Opposite.op V)) :=
      ((α 0).hom.app (Opposite.op V))
        (((holomorphicDeRhamSheafificationUnit X (TopologicalSpace.dim X.left)).f 0).app
          (Opposite.op V)
          (Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ
            (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) r))) with hαsec
    have hvalpoint : (TauCeti.integrationCochain (R := ℂ)
        (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) =>
          ↥(F'.obj.obj (Opposite.op V))) (hObj 0 0))
          ((eqToHom (hObj 0 0).symm).hom.app (Opposite.op V) αsecI)).val.val).hom
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1) =
      (constantSmoothZeroCochain (d := TopologicalSpace.dim X.left) (.op V) r)
        (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1) := by
      rw [TauCeti.integrationCochain_ιChainComplex, one_smul, constantSmoothZeroCochain_apply]
      simp only [LinearMap.smul_apply]
      have haug : (smoothOpenZeroAugmentation (d := TopologicalSpace.dim X.left) (.op V)).hom
          (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1) = 1 := by
        rw [smoothOpenZeroAugmentation_eq]
        have hc := congrArg (fun f : (ModuleCat.of ℂ ℂ) ⟶ ModuleCat.of ℂ ℂ => f.hom 1)
          (ιChainComplex_comp_smoothSimplicialZeroAugmentation
            (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet) σ0)
        exact hc
      rw [haug, smul_eq_mul, mul_one]
      have hφ0 : (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) =>
            ↥(F'.obj.obj (Opposite.op V))) (hObj 0 0))
            ((eqToHom (hObj 0 0).symm).hom.app (Opposite.op V) αsecI)).val.val =
          TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
            (fun x => (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) =>
              ↥(F'.obj.obj (Opposite.op V))) (hObj 0 0))
              ((eqToHom (hObj 0 0).symm).hom.app (Opposite.op V) αsecI)).val.val x
              (fun i => i.elim0)) := by
        ext x v
        simp only [TauCeti.RoughForm.ofFunction_apply]
        have hv : v = (fun i => i.elim0) := by
          funext i
          exact i.elim0
        rw [hv]
        symm
        apply TauCeti.RoughForm.ofFunction_apply
      rw [hφ0, TauCeti.SmoothSimplex.integral_ofFunction, hcastEq]
      simp
      rw [hαsec]
      set p : ComplexPoint X :=
        ((TauCeti.SmoothSimplex.toContinuousMap σ0
          ⟨0, TauCeti.zero_mem_fullSimplex 0⟩ : V) : ComplexPoint X) with hpdef
      have hp : p ∈ V :=
        (TauCeti.SmoothSimplex.toContinuousMap σ0
          ⟨0, TauCeti.zero_mem_fullSimplex 0⟩).property
      have hchart_eq (x : ComplexPoint X) :
          extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) x =
            extChartAt 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) x := by
        rw [TauCeti.extChartAt_modelWithCornersSelf_eq,
          TauCeti.extChartAt_modelWithCornersSelf_eq]
      have hy1 : (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p) p ∈
          chartSectionDomain X (TopologicalSpace.dim X.left) (Opposite.op V) p := by
        constructor
        · rw [hchart_eq p]
          exact (extChartAt 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) p).mapsTo
            (mem_extChartAt_source p)
        · simp only [Opposite.unop_op, Set.mem_preimage]
          rw [hchart_eq p,
            (extChartAt 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) p).left_inv
              (mem_extChartAt_source p)]
          exact hp
      have hy2 : (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p) p ∈
          (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p).target :=
        (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p).mapsTo
          (mem_extChartAt_source p)
      let z : V := ⟨p, hp⟩
      have hz : (z : ComplexPoint X) = p := rfl
      have hy1z : (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
            (z : ComplexPoint X)) (z : ComplexPoint X) ∈
          chartSectionDomain X (TopologicalSpace.dim X.left) (Opposite.op V)
            (z : ComplexPoint X) := by
        rw [hz]
        exact hy1
      have hy2z : (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
            (z : ComplexPoint X)) (z : ComplexPoint X) ∈
          (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) z).target :=
        (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) z).mapsTo
          (mem_extChartAt_source z)
      have hchart := hChart 0 V z (Algebra.DeRham.ofConstant ℂ
        (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) r)
        ((extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ)
          (z : ComplexPoint X)) (z : ComplexPoint X)) hy1z hy2z
      simp only [hz] at hchart
      have hce : chartEvaluation X (TopologicalSpace.dim X.left) (Opposite.op V) p 0
          (Algebra.DeRham.ofConstant ℂ
            (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) r)
          ((extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p) p) =
          r • ContinuousAlternatingMap.constOfIsEmpty ℂ
            (Fin (TopologicalSpace.dim X.left) → ℂ) (Fin 0) (1 : ℂ) := by
        rw [show Algebra.DeRham.ofConstant ℂ
              (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) r =
            Algebra.DeRham.mk ℂ
              (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) 0
              (algebraMap ℂ
                (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op V)) r) 0 from rfl,
          chartEvaluation_mk X (TopologicalSpace.dim X.left) (Opposite.op V) p 0 _ _ hy1]
        simp only [chartGeneratorEvaluation,
          chartSection_apply_of_mem X (TopologicalSpace.dim X.left) (Opposite.op V) p _ hy1,
          Subalgebra.coe_algebraMap]
        congr 1
        ext v
        simp [ContinuousAlternatingMap.wedgeCovectors,
          ContinuousMultilinearMap.alternatization, MultilinearMap.alternatization_apply,
          ContinuousMultilinearMap.mkPiAlgebra_apply]
      have h2 := congrFun (congrArg DFunLike.coe hchart) (fun i => i.elim0)
      have heqY : (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) p) p =
          (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) z) z := rfl
      rw [heqY, TauCeti.RoughForm.inChartAt_extChartAt_self] at h2
      rw [← heqY] at h2
      rw [hce] at h2
      have hz' : z = (TauCeti.SmoothSimplex.toContinuousMap σ0
          ⟨0, TauCeti.zero_mem_fullSimplex 0⟩) := Subtype.ext rfl
      rw [hz'] at h2
      convert h2 using 1
      simp [ContinuousAlternatingMap.restrictScalars]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    simp only [ModuleCat.hom_comp, ModuleCat.ofHom_hom, LinearMap.comp_apply]
    have hι : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom a) =
        a • (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) V : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1) := by
      have ha1 : a = a • (1 : ℂ) := by simp
      rw [ha1, map_smul]
      simp [smul_smul]
    rw [hι, map_smul, map_smul, hvalpoint, ModuleCat.hom_ofHom]
  calc constantsToHolomorphicDeRhamComplexInt X ≫
        HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
          ComplexShape.embeddingUpNat ≫
        dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal
      = HomologicalComplex.extendMap
          (constantsToHolomorphicDeRhamComplex X (TopologicalSpace.dim X.left) ≫ K.totalCoaugmentation η hη ≫
            dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal)
          ComplexShape.embeddingUpNat := by
        rw [dolbeaultTotalIntegrationInt]
        show HomologicalComplex.extendMap
            (constantsToHolomorphicDeRhamComplex X (TopologicalSpace.dim X.left))
            ComplexShape.embeddingUpNat ≫
          HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
            ComplexShape.embeddingUpNat ≫
          HomologicalComplex.extendMap
            (dolbeaultTotalIntegrationNat K hObj hVertical hHorizontal)
            ComplexShape.embeddingUpNat = _
        rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
    _ = HomologicalComplex.extendMap
          (constantsToSmoothCochainSheafComplexNat (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X))
          ComplexShape.embeddingUpNat := by rw [hNat]
    _ = constantsToSmoothCochainSheafComplexInt (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) := by
        exact (constantsToSmoothCochainSheafComplexInt_eq (d := TopologicalSpace.dim X.left)
          (Y := ComplexPoint X)).symm

/-- The total Dolbeault integration map is a quasi-isomorphism when the row
coaugmentations are. -/
theorem dolbeaultTotalIntegrationInt_quasiIso
    [SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom] [IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim X.left) → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) ∞ (ComplexPoint X)]
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
        ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a b)))
    (η : holomorphicDeRhamComplex X (TopologicalSpace.dim X.left) ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
    (α : ∀ a, holomorphicDeRhamSheaf X (TopologicalSpace.dim X.left) a ⟶
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        ((dolbeaultSheafComplex (E := Fin (TopologicalSpace.dim X.left) → ℂ) (ComplexPoint X) a).X 0))
    (hAt : ∀ a, HEq (η.f a) (α a))
    (hChart : ∀ a (U : Opens (TopCat.of (ComplexPoint X))) (z : U)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X (TopologicalSpace.dim X.left) (Opposite.op U)) a)
      (y : Fin (TopologicalSpace.dim X.left) → ℂ), y ∈ chartSectionDomain X (TopologicalSpace.dim X.left) (Opposite.op U) z.val →
      y ∈ (extChartAt 𝓘(ℝ, Fin (TopologicalSpace.dim X.left) → ℂ) z).target →
        let s := ((holomorphicDeRhamSheafificationUnit X (TopologicalSpace.dim X.left)).f a).app (Opposite.op U)
          (Submodule.Quotient.mk θ)
        TauCeti.RoughForm.inChartAt (((α a).hom.app (Opposite.op U) s).val.val) z y =
          (chartEvaluation X (TopologicalSpace.dim X.left) (Opposite.op U) z.val a θ y).restrictScalars ℝ)
    (hRows : ∀ a, QuasiIso (K.rowCoaugmentation η hη a)) :
    QuasiIso (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal) := by
  haveI : ∀ i, (AlgebraicGeometry.ComplexPoint.constantComplexSheafComplexInt X).HasHomology i :=
    fun i => inferInstance
  haveI : ∀ i, (AlgebraicGeometry.ComplexPoint.holomorphicDeRhamComplexInt X).HasHomology i :=
    fun i => inferInstance
  haveI : ∀ i, ((K.total Up).extend ComplexShape.embeddingUpNat).HasHomology i :=
    fun i => inferInstance
  have hu : QuasiIso (constantsToHolomorphicDeRhamComplexInt X ≫
      HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
        ComplexShape.embeddingUpNat) := by
    have h2 : QuasiIso (HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
        ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
        (K.quasiIso_totalCoaugmentation η hη hRows)
    exact (quasiIso_iff_comp_left _ _).mpr h2
  have htri := dolbeaultTotalIntegrationInt_comp_constantsToHolomorphicDeRham
    K hObj hVertical hHorizontal η hη α hAt hChart
  have hv : QuasiIso (constantsToSmoothCochainSheafComplexInt
      (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X)) :=
    constantsToSmoothCochainSheafComplexInt_quasiIso
  have htri' : (constantsToHolomorphicDeRhamComplexInt X ≫
        HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
          ComplexShape.embeddingUpNat) ≫
        dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal =
      constantsToSmoothCochainSheafComplexInt
        (d := TopologicalSpace.dim X.left) (Y := ComplexPoint X) :=
    (CategoryTheory.Category.assoc (constantsToHolomorphicDeRhamComplexInt X)
      (HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
        ComplexShape.embeddingUpNat)
      (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal)).symm.trans htri
  haveI := hu
  haveI : QuasiIso ((constantsToHolomorphicDeRhamComplexInt X ≫
        HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
          ComplexShape.embeddingUpNat) ≫
        dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal) := by
    rw [htri']
    exact hv
  exact quasiIso_of_comp_left
    (constantsToHolomorphicDeRhamComplexInt X ≫
      HomologicalComplex.extendMap (K.totalCoaugmentation η hη)
        ComplexShape.embeddingUpNat)
    (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal)

end HodgeAtoms
