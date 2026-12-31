module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.etale_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusVectPullbackComp
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_lci_base_change_transition
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
import StacksFrontier.NumberTheory.Drinfeld.Shtuka.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
open TauCeti.AlgebraicGeometry (PrestableFamily)
open Pseudofunctor.LocallyDiscreteOpToCat Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The affine check for a degree-zero factor comparison, as in
`IsNormalizedLCIBaseChange`. -/
private def IsNormalizedE0
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (e₀ : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≅
      (Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1)) : Prop :=
  ∀ {R T K L : Type u} [CommRing R] [CommRing T] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra T L] [Algebra R T] [Algebra K L] [Algebra R L]
    [IsScalarTower R T L] [IsScalarTower R K L]
    {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of T) ⟶ S'}
    [IsOpenImmersion aS] [IsOpenImmersion aS']
    (U : AffineLCIChartPresentation A (B := K) aS)
    (V : AffineLCIChartPresentation A' (B := L) aS')
    (φ : U.extension.Hom V.extension)
    (_ : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS)
    (_ : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient)
    (hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source),
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    letI : IsOpenImmersion V.ambient := V.ambientOpen
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion A'.i := A'.regular.1
    let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
      U.overBase U.cartesian
    let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
      V.overBase V.cartesian
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    ((Scheme.Modules.pullback V.source).mapIso e₀ ≪≫ a'.1.exists.choose).hom =
      ((Scheme.Modules.pullbackComp V.source k).app
          ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
        (Scheme.Modules.pullbackCongr hW).app
          ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
        ((Scheme.Modules.pullbackComp ρ U.source).app
          ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))).symm ≪≫
        (Scheme.Modules.pullback ρ).mapIso (a.1.exists.choose) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app
          (ModuleCat.of K U.extension.CotangentSpace) ≪≫
        (tilde.functor (.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of K U.extension.CotangentSpace))).hom ≫
      (tilde.functor (.of L)).map
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L))

/-- The affine check for a degree-minus-one factor comparison, as in
`IsNormalizedLCIBaseChange`. -/
private def IsNormalizedE1
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (e₁ : (Scheme.Modules.pullback k).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≅
      (@Scheme.Hom.conormal _ _ A'.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj) : Prop :=
  ∀ {R T K L : Type u} [CommRing R] [CommRing T] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra T L] [Algebra R T] [Algebra K L] [Algebra R L]
    [IsScalarTower R T L] [IsScalarTower R K L]
    {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of T) ⟶ S'}
    [IsOpenImmersion aS] [IsOpenImmersion aS']
    (U : AffineLCIChartPresentation A (B := K) aS)
    (V : AffineLCIChartPresentation A' (B := L) aS')
    (φ : U.extension.Hom V.extension)
    (_ : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS)
    (_ : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient)
    (hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source),
    letI : IsOpenImmersion U.ambient := U.ambientOpen
    letI : IsOpenImmersion V.ambient := V.ambientOpen
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion A'.i := A'.regular.1
    let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
      U.overBase U.cartesian
    let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
      V.overBase V.cartesian
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    ((Scheme.Modules.pullback V.source).mapIso e₁ ≪≫ a'.2.choose_spec.exists.choose).hom =
      ((Scheme.Modules.pullbackComp V.source k).app
          ((@Scheme.Hom.conormal _ _ A.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≪≫
        (Scheme.Modules.pullbackCongr hW).app
          ((@Scheme.Hom.conormal _ _ A.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≪≫
        ((Scheme.Modules.pullbackComp ρ U.source).app
          ((@Scheme.Hom.conormal _ _ A.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)).symm ≪≫
        (Scheme.Modules.pullback ρ).mapIso (a.2.choose_spec.exists.choose) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app
          (ModuleCat.of K U.extension.Cotangent) ≪≫
        (tilde.functor (.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of K U.extension.Cotangent))).hom ≫
      (tilde.functor (.of L)).map
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L))

/-- Section-level naturality of `(Scheme.Modules.pullbackComp v i').inv`. -/
private lemma pullbackComp_inv_naturality_app
    {W' P' U : Scheme.{u}} (v : U ⟶ W') (i' : W' ⟶ P') {M N : P'.Modules} (φ : M ⟶ N)
    (O : U.Opens) (s : Γ((Scheme.Modules.pullback (v ≫ i')).obj M, O)) :
    ((Scheme.Modules.pullback v).map ((Scheme.Modules.pullback i').map φ)).app O
        (((Scheme.Modules.pullbackComp v i').inv.app M).app O s) =
      ((Scheme.Modules.pullbackComp v i').inv.app N).app O
        (((Scheme.Modules.pullback (v ≫ i')).map φ).app O s) := by
  have h := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f O s)
    ((Scheme.Modules.pullbackComp v i').inv.naturality φ)
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  exact h.symm

/-- Coherence of section pullbacks along a commuting square of scheme morphisms
and a compatible affine source morphism. -/
private lemma pullback_trans_sV
    {W W' P P' : Scheme.{u}} {i : W ⟶ P} {i' : W' ⟶ P'} {k : W' ⟶ W} {l : P' ⟶ P}
    (hi : k ≫ i = i' ≫ l)
    {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    {U_src : Spec (CommRingCat.of K) ⟶ W} {V_src : Spec (CommRingCat.of L) ⟶ W'}
    (hW : V_src ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U_src)
    (M : P.Modules) (UU : P.Opens) (VV : P'.Opens) (hVV_l : VV ≤ l ⁻¹ᵁ UU)
    (hUU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (U_src ≫ i) ⁻¹ᵁ UU)
    (hVV : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ (V_src ≫ i') ⁻¹ᵁ VV)
    (sx : Γ(M, UU)) :
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let sU : Γ((Scheme.Modules.pullback U_src).obj ((Scheme.Modules.pullback i).obj M), ⊤) :=
      ((Scheme.Modules.pullbackComp U_src i).inv.app M).app ⊤
        ((U_src ≫ i).pullbackSectionsLE M UU ⊤ hUU sx)
    let hV_k_to_ρU :
        (Scheme.Modules.pullback V_src).obj
          ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback i).obj M)) ≅
        (Scheme.Modules.pullback ρ).obj
          ((Scheme.Modules.pullback U_src).obj ((Scheme.Modules.pullback i).obj M)) :=
      (Scheme.Modules.pullbackComp V_src k).app ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackCongr hW).app ((Scheme.Modules.pullback i).obj M) ≪≫
        ((Scheme.Modules.pullbackComp ρ U_src).app ((Scheme.Modules.pullback i).obj M)).symm
    let sV := hV_k_to_ρU.inv.app ⊤ (ρ.pullbackSections _ ⊤ sU)
    let trans :
        (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback i).obj M) ≅
        (Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback l).obj M) :=
      (Scheme.Modules.pullbackComp k i).app M ≪≫
        (Scheme.Modules.pullbackCongr hi).app M ≪≫
        ((Scheme.Modules.pullbackComp i' l).app M).symm
    ((Scheme.Modules.pullback V_src).map trans.hom).app ⊤ sV =
      ((Scheme.Modules.pullbackComp V_src i').inv.app ((Scheme.Modules.pullback l).obj M)).app ⊤
        ((V_src ≫ i').pullbackSectionsLE ((Scheme.Modules.pullback l).obj M) VV ⊤ hVV
          (l.pullbackSectionsLE M UU VV hVV_l sx)) := by
  intro ρ sU hV_k_to_ρU sV trans
  let ψ : (Scheme.Modules.pullback V_src).obj
        ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback l).obj M)) ≅
      (Scheme.Modules.pullback ((V_src ≫ i') ≫ l)).obj M :=
    (Scheme.Modules.pullbackComp V_src i').app ((Scheme.Modules.pullback l).obj M) ≪≫
      (Scheme.Modules.pullbackComp (V_src ≫ i') l).app M
  suffices hψ :
      ψ.hom.app ⊤ (((Scheme.Modules.pullback V_src).map trans.hom).app ⊤ sV) =
        ψ.hom.app ⊤ (((Scheme.Modules.pullbackComp V_src i').inv.app
          ((Scheme.Modules.pullback l).obj M)).app ⊤
            ((V_src ≫ i').pullbackSectionsLE ((Scheme.Modules.pullback l).obj M) VV ⊤ hVV
              (l.pullbackSectionsLE M UU VV hVV_l sx))) by
    have h1 := congrArg (ψ.inv.app ⊤) hψ
    have hc1 := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
      (((Scheme.Modules.pullback V_src).map trans.hom).app ⊤ sV)) ψ.hom_inv_id
    have hc2 := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
      (((Scheme.Modules.pullbackComp V_src i').inv.app ((Scheme.Modules.pullback l).obj M)).app ⊤
        ((V_src ≫ i').pullbackSectionsLE ((Scheme.Modules.pullback l).obj M) VV ⊤ hVV
          (l.pullbackSectionsLE M UU VV hVV_l sx)))) ψ.hom_inv_id
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc1 hc2
    exact hc1.symm.trans (h1.trans hc2)
  have h_full : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ ((V_src ≫ i') ≫ l) ⁻¹ᵁ UU := by
    intro z hz
    exact hVV_l (hVV hz)
  have hrhs : ψ.hom.app ⊤ (((Scheme.Modules.pullbackComp V_src i').inv.app
      ((Scheme.Modules.pullback l).obj M)).app ⊤
        ((V_src ≫ i').pullbackSectionsLE ((Scheme.Modules.pullback l).obj M) VV ⊤ hVV
          (l.pullbackSectionsLE M UU VV hVV_l sx))) =
      ((V_src ≫ i') ≫ l).pullbackSectionsLE M UU ⊤ h_full sx := by
    dsimp only [ψ, Iso.trans_hom, Iso.app_hom]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hc := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
      ((V_src ≫ i').pullbackSectionsLE ((Scheme.Modules.pullback l).obj M) VV ⊤ hVV
        (l.pullbackSectionsLE M UU VV hVV_l sx)))
      ((Scheme.Modules.pullbackComp V_src i').app ((Scheme.Modules.pullback l).obj M)).inv_hom_id
    dsimp only [Iso.app_hom, Iso.app_inv] at hc
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
    rw [hc]
    have hcomp := Scheme.Hom.pullbackSectionsLE_comp l M UU (V_src ≫ i') VV hVV_l hVV sx
    have h2 := congrArg (((Scheme.Modules.pullbackComp (V_src ≫ i') l).hom.app M).app ⊤) hcomp.symm
    have hc2 := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
      (((V_src ≫ i') ≫ l).pullbackSectionsLE M UU ⊤ h_full sx))
      ((Scheme.Modules.pullbackComp (V_src ≫ i') l).app M).inv_hom_id
    dsimp only [Iso.app_hom, Iso.app_inv] at hc2
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc2
    exact h2.trans hc2
  have h_eq : ρ ≫ (U_src ≫ i) = (V_src ≫ i') ≫ l := by
    rw [← Category.assoc, ← hW, Category.assoc, hi, Category.assoc]
  have hmor : hV_k_to_ρU.inv ≫ (Scheme.Modules.pullback V_src).map trans.hom ≫ ψ.hom =
      (Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullbackComp U_src i).hom.app M) ≫
        (Scheme.Modules.pullbackComp ρ (U_src ≫ i)).hom.app M ≫
        (Scheme.Modules.pullbackCongr h_eq).hom.app M := by
    have collapseRight :
        (Scheme.Modules.pullback V_src).map ((Scheme.Modules.pullbackComp i' l).inv.app M) ≫
          (Scheme.Modules.pullbackComp V_src i').hom.app ((Scheme.Modules.pullback l).obj M) ≫
          (Scheme.Modules.pullbackComp (V_src ≫ i') l).hom.app M =
        (Scheme.Modules.pullbackComp V_src (i' ≫ l)).hom.app M ≫
          eqToHom (by simp only [Category.assoc]) := by
      apply (cancel_epi ((Scheme.Modules.pullbackComp V_src (i' ≫ l)).inv.app M)).1
      simp only [Scheme.Modules.pseudofunctor_associativity_app, Iso.inv_hom_id_app_assoc]
    have congrSecond {X Y Z : Scheme.{u}} (a : X ⟶ Y) {v w : Y ⟶ Z} (hv : v = w)
        (N : Z.Modules) {Q : X.Modules} (m : (Scheme.Modules.pullback (a ≫ w)).obj N ⟶ Q) :
        (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr hv).hom.app N) ≫
            (Scheme.Modules.pullbackComp a w).hom.app N ≫ m =
          (Scheme.Modules.pullbackComp a v).hom.app N ≫ eqToHom (by rw [hv]) ≫ m := by
      subst hv
      simp [Scheme.Modules.pullbackCongr]
    dsimp only [hV_k_to_ρU, trans, ψ, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv]
    simp only [Functor.map_comp, Category.assoc]
    rw [collapseRight, congrSecond V_src hi M]
    rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
    simp only [Iso.inv_hom_id_app_assoc]
    have hcongr_inv : (Scheme.Modules.pullbackCongr hW).inv.app ((Scheme.Modules.pullback i).obj M) =
        (Scheme.Modules.pullbackCongr hW.symm).hom.app ((Scheme.Modules.pullback i).obj M) := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hcongr_inv, Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hW.symm i]
    dsimp only [ρ]
    rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hlhs : ψ.hom.app ⊤ (((Scheme.Modules.pullback V_src).map trans.hom).app ⊤ sV) =
      ((V_src ≫ i') ≫ l).pullbackSectionsLE M UU ⊤ h_full sx := by
    have happ := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤ (ρ.pullbackSections _ ⊤ sU)) hmor
    change (hV_k_to_ρU.inv ≫ (Scheme.Modules.pullback V_src).map trans.hom ≫ ψ.hom).app ⊤
      (ρ.pullbackSections _ ⊤ sU) = _
    rw [happ]
    change ((Scheme.Modules.pullbackCongr h_eq).hom.app M).app ⊤
      (((Scheme.Modules.pullbackComp ρ (U_src ≫ i)).hom.app M).app ⊤
        (((Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullbackComp U_src i).hom.app M)).app ⊤
          (ρ.pullbackSections _ ⊤ sU))) = _
    have h1 : ((Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullbackComp U_src i).hom.app M)).app ⊤
        (ρ.pullbackSections _ ⊤ sU) =
        ρ.pullbackSections _ ⊤ ((U_src ≫ i).pullbackSectionsLE M UU ⊤ hUU sx) := by
      rw [← Scheme.Hom.pullbackSectionsLE_top ρ, Scheme.Hom.pullbackSectionsLE_naturality,
        Scheme.Hom.pullbackSectionsLE_top]
      congr 1
      have hc := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
        ((U_src ≫ i).pullbackSectionsLE M UU ⊤ hUU sx))
        ((Scheme.Modules.pullbackComp U_src i).app M).inv_hom_id
      dsimp only [Iso.app_hom, Iso.app_inv] at hc
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      exact hc
    rw [h1]
    have h_pre : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ (ρ ≫ (U_src ≫ i)) ⁻¹ᵁ UU := by
      rw [h_eq]; exact h_full
    have h2 : ((Scheme.Modules.pullbackComp ρ (U_src ≫ i)).hom.app M).app ⊤
        (ρ.pullbackSections _ ⊤ ((U_src ≫ i).pullbackSectionsLE M UU ⊤ hUU sx)) =
        (ρ ≫ (U_src ≫ i)).pullbackSectionsLE M UU ⊤ h_pre sx := by
      rw [← Scheme.Hom.pullbackSectionsLE_top ρ]
      have hcomp := Scheme.Hom.pullbackSectionsLE_comp (U_src ≫ i) M UU ρ ⊤ hUU ρ.preimage_top.ge sx
      have hc := congrArg (fun φ : _ ⟶ _ => Scheme.Modules.Hom.app φ ⊤
        ((ρ ≫ (U_src ≫ i)).pullbackSectionsLE M UU ⊤ h_pre sx))
        ((Scheme.Modules.pullbackComp ρ (U_src ≫ i)).app M).inv_hom_id
      dsimp only [Iso.app_hom, Iso.app_inv] at hc
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      exact (congrArg (((Scheme.Modules.pullbackComp ρ (U_src ≫ i)).hom.app M).app ⊤) hcomp.symm).trans hc
    rw [h2]
    exact Scheme.Hom.pullbackSectionsLE_congr (ρ ≫ (U_src ≫ i)) M UU ⊤ h_pre h_eq sx
  exact hlhs.trans hrhs.symm

/-- On a commuting square of affine opens into ambient schemes, the ring map of `l`
transports coordinate sections via `φ`. -/
private lemma ambient_appLE_eq
    {P P' : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    {l : P' ⟶ P} {a : Spec (CommRingCat.of A) ⟶ P} {a' : Spec (CommRingCat.of B) ⟶ P'}
    [IsOpenImmersion a] [IsOpenImmersion a'] {φ : A →+* B}
    (hP : a' ≫ l = Spec.map (CommRingCat.ofHom φ) ≫ a)
    (hVV_l : a' ''ᵁ ⊤ ≤ l ⁻¹ᵁ (a ''ᵁ ⊤)) (x : A) :
    let eU := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
    let eV := (a'.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv
    l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l (eU.symm x) = eV.symm (φ x) := by
  intro eU eV
  have htop_V : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ a' ⁻¹ᵁ (a' ''ᵁ ⊤) := by simp
  have htop_U : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ a ⁻¹ᵁ (a ''ᵁ ⊤) := by simp
  apply (ConcreteCategory.bijective_of_isIso (a'.appIso ⊤).hom).1
  have happV : (a'.appIso ⊤).hom = a'.appLE (a' ''ᵁ ⊤) ⊤ htop_V := by
    simp [Scheme.Hom.appIso_hom']
  have happU : (a.appIso ⊤).hom = a.appLE (a ''ᵁ ⊤) ⊤ htop_U := by
    simp [Scheme.Hom.appIso_hom']
  have hle1 : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ (a' ≫ l) ⁻¹ᵁ (a ''ᵁ ⊤) :=
    htop_V.trans ((TopologicalSpace.Opens.map a'.base).map (homOfLE hVV_l)).le
  have hle2 : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
      (Spec.map (CommRingCat.ofHom φ) ≫ a) ⁻¹ᵁ (a ''ᵁ ⊤) := by
    rw [← hP]; exact hle1
  have h1 : l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l ≫ a'.appLE (a' ''ᵁ ⊤) ⊤ htop_V =
      (a' ≫ l).appLE (a ''ᵁ ⊤) ⊤ hle1 :=
    Scheme.Hom.appLE_comp_appLE a' l (a ''ᵁ ⊤) (a' ''ᵁ ⊤) ⊤ hVV_l htop_V
  have h2 : (a' ≫ l).appLE (a ''ᵁ ⊤) ⊤ hle1 =
      (Spec.map (CommRingCat.ofHom φ) ≫ a).appLE (a ''ᵁ ⊤) ⊤ hle2 :=
    Scheme.Hom.congr_appLE (a' ≫ l) hP (a ''ᵁ ⊤) ⊤ hle1 hle2
  have h3 : a.appLE (a ''ᵁ ⊤) ⊤ htop_U ≫ (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤
        (Spec.map (CommRingCat.ofHom φ)).preimage_top.ge =
      (Spec.map (CommRingCat.ofHom φ) ≫ a).appLE (a ''ᵁ ⊤) ⊤ hle2 :=
    Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ)) a (a ''ᵁ ⊤) ⊤ ⊤ htop_U _
  have hchain : l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l ≫ (a'.appIso ⊤).hom =
      (a.appIso ⊤).hom ≫ (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rw [happV, happU, h1, h2, ← h3, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    congr 1
  have happ := congrArg (fun m : Γ(P, a ''ᵁ ⊤) ⟶ Γ(Spec (CommRingCat.of B), ⊤) => m.hom (eU.symm x)) hchain
  change (a'.appIso ⊤).hom.hom (l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l (eU.symm x)) =
    (a'.appIso ⊤).hom.hom (eV.symm (φ x))
  rw [show (a'.appIso ⊤).hom.hom (l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l (eU.symm x)) =
      (l.appLE (a ''ᵁ ⊤) (a' ''ᵁ ⊤) hVV_l ≫ (a'.appIso ⊤).hom).hom (eU.symm x) from rfl, happ]
  change (Spec.map (CommRingCat.ofHom φ)).appTop.hom ((a.appIso ⊤).hom.hom (eU.symm x)) = _
  have heU : (a.appIso ⊤).hom.hom (eU.symm x) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom x :=
    Iso.inv_hom_id_apply (a.appIso ⊤) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom x)
  have heV : (a'.appIso ⊤).hom.hom (eV.symm (φ x)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (φ x) :=
    Iso.inv_hom_id_apply (a'.appIso ⊤) ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (φ x))
  rw [heU, heV]
  exact (congrArg (fun m : CommRingCat.of A ⟶ Γ(Spec (CommRingCat.of B), ⊤) => m.hom x)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

/-- Base-change isomorphism for relative differentials of a Cartesian square of schemes,
characterized on pulled-back universal differentials. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison.0.HodgeAtoms.exists_omega_baseChange_iso"]
lemma exists_omega_baseChange_iso
    {P P' S S' : Scheme.{u}} {p : P ⟶ S} {p' : P' ⟶ S'} {l : P' ⟶ P} {g : S' ⟶ S}
    (hl : IsPullback l p' p g) :
    ∃ eAmb : (Scheme.Modules.pullback l).obj ((schemeDifferentialPair p).1) ≅
        (schemeDifferentialPair p').1,
      ∀ (O : P.Opens) (O' : P'.Opens) (hOO' : O' ≤ l ⁻¹ᵁ O) (s : Γ(P, O)),
        eAmb.hom.app O' (l.pullbackSectionsLE ((schemeDifferentialPair p).1) O O' hOO'
          ((schemeDifferentialPair p).2.d s)) =
        (schemeDifferentialPair p').2.d (l.appLE O O' hOO' s) := by
  let eP : (schemeDifferentialPair p).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)).symm
  let eP' : (schemeDifferentialPair p').1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p' :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p')).symm
  have hcompatP : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).postcomp eP.inv.val =
      (schemeDifferentialPair p).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p)
  have hcompatP' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p').postcomp eP'.inv.val =
      (schemeDifferentialPair p').2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap p')
  let c := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap l p p' g hl.w
  haveI : IsIso c := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback l p' p g hl
  let eAmb : (Scheme.Modules.pullback l).obj ((schemeDifferentialPair p).1) ≅
      (schemeDifferentialPair p').1 :=
    (Scheme.Modules.pullback l).mapIso eP ≪≫ asIso c ≪≫ eP'.symm
  have heAmb_d : ∀ (O : P.Opens) (s : Γ(P, O)),
      (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ eAmb.hom).app O)
          ((schemeDifferentialPair p).2.d s) =
        (schemeDifferentialPair p').2.d (l.c.app (op O) s) := by
    intro O s
    have h1 : Scheme.Modules.Hom.app eP.hom O ((schemeDifferentialPair p).2.d s) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s := by
      have hc : eP.inv.val.app (op O) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s) =
          (schemeDifferentialPair p).2.d s :=
        PresheafOfModulesOfCommRing.Derivation.congr_d hcompatP s
      have hcomp1 : eP.hom.val.app (op O)
          (eP.inv.val.app (op O) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s)) =
          (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s :=
        congrArg (fun f : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p ⟶
            Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p =>
          f.val.app (op O) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s)) eP.inv_hom_id
      exact (congrArg (Scheme.Modules.Hom.app eP.hom O) hc.symm).trans hcomp1
    have h3 : Scheme.Modules.Hom.app eP'.inv (l ⁻¹ᵁ O)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p').d (l.c.app (op O) s)) =
        (schemeDifferentialPair p').2.d (l.c.app (op O) s) :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompatP' (l.c.app (op O) s)
    have h2 : (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p') c).app O)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d s) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p').d (l.c.app (op O) s) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d (f := l) (p := p) (p' := p') g hl.w O s
    have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ eAmb.hom =
        eP.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ c ≫
          (Scheme.Modules.pushforward l).map eP'.inv) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv_naturality_left _ _)
        (congrArg (eP.hom ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv_naturality_right _ _))
    have hA : (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _
          eAmb.hom).app O) ((schemeDifferentialPair p).2.d s) =
        ((Scheme.Modules.pushforward l).map eP'.inv).app O
          (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ c).app O
            (Scheme.Modules.Hom.app eP.hom O ((schemeDifferentialPair p).2.d s))) := by
      rw [hhomEq]; rfl
    have hB : ((Scheme.Modules.pushforward l).map eP'.inv).app O
          (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ c).app O
            (Scheme.Modules.Hom.app eP.hom O ((schemeDifferentialPair p).2.d s))) =
        Scheme.Modules.Hom.app eP'.inv (l ⁻¹ᵁ O)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p').d (l.c.app (op O) s)) :=
      (congrArg (fun x => ((Scheme.Modules.pushforward l).map eP'.inv).app O
          (((Scheme.Modules.pullbackPushforwardAdjunction l).homEquiv _ _ c).app O x)) h1).trans
        ((congrArg (((Scheme.Modules.pushforward l).map eP'.inv).app O) h2).trans
          (congrArg (· ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p').d
              (l.c.app (op O) s)))
            (Scheme.Modules.pushforward_map_app l eP'.inv O)))
    exact hA.trans (hB.trans h3)
  refine ⟨eAmb, fun O O' hOO' s => ?_⟩
  erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  have hnat := PresheafOfModules.naturality_apply eAmb.hom.val (homOfLE hOO').op
    (((Scheme.Modules.pullbackPushforwardAdjunction l).unit.app
        ((schemeDifferentialPair p).1)).app O
      ((schemeDifferentialPair p).2.d s))
  erw [hnat]
  have hU := heAmb_d O s
  erw [Adjunction.homEquiv_unit] at hU
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hU
  erw [hU]
  exact ((schemeDifferentialPair p').2.d_map (homOfLE hOO').op (l.c.app (op O) s)).symm

/-- The restriction of a differential comparison respecting universal derivations
passes every affine degree-zero test. -/
private lemma lci_differential_affine_spec
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l)
    (eAmb : (Scheme.Modules.pullback l).obj (schemeDifferentialPair A.p).1 ≅
      (schemeDifferentialPair A'.p).1)
    (heAmb_pull : ∀ (O : A.P.Opens) (O' : A'.P.Opens) (h : O' ≤ l ⁻¹ᵁ O) (s : Γ(A.P, O)),
      eAmb.hom.app O' (l.pullbackSectionsLE (schemeDifferentialPair A.p).1 O O' h
        ((schemeDifferentialPair A.p).2.d s)) =
      (schemeDifferentialPair A'.p).2.d (l.appLE O O' h s)) :
    ∃ e₀ : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj
        (schemeDifferentialPair A.p).1) ≅ (Scheme.Modules.pullback A'.i).obj
        (schemeDifferentialPair A'.p).1, e₀.hom = (Stacks.AlgebraicGeometry.modulesPullbackSquareIso hi.w).hom.app
        (schemeDifferentialPair A.p).1 ≫ (Scheme.Modules.pullback A'.i).map eAmb.hom ∧
      IsNormalizedE0 (g := g) (gC := gC) A A' k l e₀ := by
  let trans : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≅
      (Scheme.Modules.pullback A'.i).obj ((Scheme.Modules.pullback l).obj ((schemeDifferentialPair A.p).1)) :=
    (Scheme.Modules.pullbackComp k A.i).app ((schemeDifferentialPair A.p).1) ≪≫
      (Scheme.Modules.pullbackCongr hi.w).app ((schemeDifferentialPair A.p).1) ≪≫
      ((Scheme.Modules.pullbackComp A'.i l).app ((schemeDifferentialPair A.p).1)).symm
  let e₀ : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≅
      (Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1) :=
    trans ≪≫ (Scheme.Modules.pullback A'.i).mapIso eAmb
  refine ⟨e₀, rfl, ?_⟩
  intro R T K L _ _ _ _ _ _ _ _ _ _ _ aS aS' _ _ U V φ hS hP hW
  letI : IsOpenImmersion U.ambient := U.ambientOpen
  letI : IsOpenImmersion V.ambient := V.ambientOpen
  letI : IsClosedImmersion A.i := A.regular.1
  letI : IsClosedImmersion A'.i := A'.regular.1
  let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
    U.overBase U.cartesian
  let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
    V.overBase V.cartesian
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let α := a.1.exists.choose
  let α' := a'.1.exists.choose
  let hV_k_to_ρU :
      (Scheme.Modules.pullback V.source).obj
        ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))) ≅
      (Scheme.Modules.pullback ρ).obj
        ((Scheme.Modules.pullback U.source).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))) :=
    (Scheme.Modules.pullbackComp V.source k).app
        ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
      (Scheme.Modules.pullbackCongr hW).app
        ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
      ((Scheme.Modules.pullbackComp ρ U.source).app
        ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))).symm
  let isoDom : (Scheme.Modules.pullback V.source).obj
      ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))) ≅
      tilde (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace)) :=
    hV_k_to_ρU ≪≫
      (Scheme.Modules.pullback ρ).mapIso α ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app
        (ModuleCat.of K U.extension.CotangentSpace) ≪≫
      (tilde.functor (.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of K U.extension.CotangentSpace))
  change ((Scheme.Modules.pullback V.source).mapIso e₀ ≪≫ α').hom =
    isoDom.hom ≫ (tilde.functor (.of L)).map
      (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L))
  suffices hmain : isoDom.inv ≫ ((Scheme.Modules.pullback V.source).mapIso e₀ ≪≫ α').hom =
      (tilde.functor (.of L)).map
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)) by
    exact (Iso.hom_inv_id_assoc isoDom _).symm.trans (congrArg (isoDom.hom ≫ ·) hmain)
  let M_dom : ModuleCat.{u} (CommRingCat.of L) :=
    ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace)
  let M_tgt : ModuleCat.{u} (CommRingCat.of L) :=
    ModuleCat.of L V.extension.CotangentSpace
  let lhsMor : tilde M_dom ⟶ tilde M_tgt :=
    isoDom.inv ≫ ((Scheme.Modules.pullback V.source).mapIso e₀ ≪≫ α').hom
  let rhsMor : tilde M_dom ⟶ tilde M_tgt :=
    (tilde.functor (.of L)).map
      (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L))
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext (R := CommRingCat.of L) (M := M_dom)
  let ΦL : M_dom ⟶ moduleSpecΓFunctor.obj (tilde M_tgt) :=
    (tilde.adjunction (R := CommRingCat.of L)).homEquiv M_dom (tilde M_tgt) lhsMor
  let ΦR : M_dom ⟶ moduleSpecΓFunctor.obj (tilde M_tgt) :=
    (tilde.adjunction (R := CommRingCat.of L)).homEquiv M_dom (tilde M_tgt) rhsMor
  change ∀ m : M_dom, ΦL m = ΦR m
  have hgen : ∀ x : U.extension.Ring,
      ΦL ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) =
      ΦR ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) := by
    intro x
    let UU := U.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of U.extension.Ring)).Opens)
    let VV := V.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of V.extension.Ring)).Opens)
    let eU := (U.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of U.extension.Ring)).commRingCatIsoToRingEquiv
    let eV := (V.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of V.extension.Ring)).commRingCatIsoToRingEquiv
    have hUU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (U.source ≫ A.i) ⁻¹ᵁ UU := by
      rw [U.cartesian.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap U.extension.Ring K))) ⁻¹ᵁ
        (U.ambient ⁻¹ᵁ (U.ambient ''ᵁ ⊤))
      rw [U.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
    have hVV : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ (V.source ≫ A'.i) ⁻¹ᵁ VV := by
      rw [V.cartesian.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) ⁻¹ᵁ
        (V.ambient ⁻¹ᵁ (V.ambient ''ᵁ ⊤))
      rw [V.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
    have hVV_l : VV ≤ l ⁻¹ᵁ UU := by
      rintro z ⟨y, -, rfl⟩
      change l.base (V.ambient.base y) ∈ UU
      have hy : l.base (V.ambient.base y) =
          U.ambient.base ((Spec.map (CommRingCat.ofHom φ.toRingHom)).base y) := by
        exact congrArg (fun m : _ ⟶ A.P => m.base y) hP
      rw [hy]
      exact ⟨_, trivial, rfl⟩
    let sx : Γ((schemeDifferentialPair A.p).1, UU) :=
        (schemeDifferentialPair A.p).2.d (X := op UU) (eU.symm x)
    let sU : Γ((Scheme.Modules.pullback U.source).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)), ⊤) :=
      ((Scheme.Modules.pullbackComp U.source A.i).inv.app ((schemeDifferentialPair A.p).1)).app ⊤
        ((U.source ≫ A.i).pullbackSectionsLE ((schemeDifferentialPair A.p).1) UU ⊤ hUU sx)
    let sV := hV_k_to_ρU.inv.app ⊤ (ρ.pullbackSections _ ⊤ sU)
    have hα_sU : α.hom.app ⊤ sU =
        tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K U.extension.CotangentSpace) ⊤
          ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x) := by
      dsimp only [sU]
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      exact a.1.exists.choose_spec x
    have hisoDom_sV : isoDom.hom.app ⊤ sV =
        tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
          ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) := by
      have hc := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ (ρ.pullbackSections _ ⊤ sU))
        hV_k_to_ρU.inv_hom_id
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      change (((tilde.functor (.of L)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of K U.extension.CotangentSpace)).hom).app ⊤)
        ((((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap K L))).app
              (ModuleCat.of K U.extension.CotangentSpace)).hom.app ⊤)
          (((Scheme.Modules.pullback ρ).map α.hom).app ⊤ (hV_k_to_ρU.hom.app ⊤ sV))) = _
      rw [hc]
      have hnat : ((Scheme.Modules.pullback ρ).map α.hom).app ⊤ (ρ.pullbackSections _ ⊤ sU) =
          ρ.pullbackSections _ ⊤ (α.hom.app ⊤ sU) := by
        erw [← Scheme.Hom.pullbackSectionsLE_top ρ, Scheme.Hom.pullbackSectionsLE_naturality,
          Scheme.Hom.pullbackSectionsLE_top]
      erw [hnat, hα_sU]
      have h2 := TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
        (CommRingCat.ofHom (algebraMap K L)) (ModuleCat.of K U.extension.CotangentSpace)
        ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)
      erw [Scheme.Hom.pullbackSections_apply, h2]
      have tilde_map_toOpen {M1 M2 : ModuleCat.{u} (CommRingCat.of L)} (ψ : M1 ⟶ M2) (m : M1) :
          ((tilde.functor (.of L)).map ψ).app ⊤ (tilde.toOpen M1 ⊤ m) = tilde.toOpen M2 ⊤ (ψ m) :=
        congrArg (fun g : M1 ⟶ _ => g m) (tilde.toOpen_map_app ψ ⊤)
      erw [tilde_map_toOpen]
      erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    have hinv_sV : isoDom.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
        ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x))) = sV := by
      rw [← hisoDom_sV]
      have hc := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ sV) isoDom.hom_inv_id
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      exact hc
    have hl_app : l.appLE UU VV hVV_l (eU.symm x) = eV.symm (φ.toRingHom x) :=
      ambient_appLE_eq hP hVV_l x
    have htrans_sV := pullback_trans_sV hi.w hW
        ((schemeDifferentialPair A.p).1) UU VV hVV_l hUU hVV sx
    have he0_sV : ((Scheme.Modules.pullback V.source).map e₀.hom).app ⊤ sV =
        ((Scheme.Modules.pullbackComp V.source A'.i).inv.app
            ((schemeDifferentialPair A'.p).1)).app ⊤
          ((V.source ≫ A'.i).pullbackSectionsLE ((schemeDifferentialPair A'.p).1) VV ⊤ hVV
            ((schemeDifferentialPair A'.p).2.d (X := op VV) (eV.symm (φ.toRingHom x)))) := by
      dsimp only [e₀, Iso.trans_hom, Functor.mapIso_hom]
      rw [Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      erw [htrans_sV]
      exact (pullbackComp_inv_naturality_app V.source A'.i eAmb.hom ⊤ _).trans
        (congrArg (((Scheme.Modules.pullbackComp V.source A'.i).inv.app
            ((schemeDifferentialPair A'.p).1)).app ⊤)
          (by erw [Scheme.Hom.pullbackSectionsLE_naturality, heAmb_pull UU VV hVV_l (eU.symm x), hl_app]))
    have hL : ΦL ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) =
        tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤
          ((1 : L) ⊗ₜ[V.extension.Ring] KaehlerDifferential.D T V.extension.Ring (φ.toRingHom x)) := by
      change α'.hom.app ⊤ (((Scheme.Modules.pullback V.source).map e₀.hom).app ⊤
        (isoDom.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
          ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x))))) = _
      rw [hinv_sV, he0_sV]
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      exact a'.1.exists.choose_spec (φ.toRingHom x)
    have hR : ΦR ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) =
        tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤
          ((1 : L) ⊗ₜ[V.extension.Ring] KaehlerDifferential.D T V.extension.Ring (φ.toRingHom x)) := by
      change rhsMor.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤ _) = _
      have tilde_map_toOpen {M1 M2 : ModuleCat.{u} (CommRingCat.of L)} (ψ : M1 ⟶ M2) (m : M1) :
          ((tilde.functor (.of L)).map ψ).app ⊤ (tilde.toOpen M1 ⊤ m) = tilde.toOpen M2 ⊤ (ψ m) :=
        congrArg (fun g : M1 ⟶ _ => g m) (tilde.toOpen_map_app ψ ⊤)
      erw [tilde_map_toOpen]
      refine congrArg (tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤) ?_
      change (Algebra.Extension.CotangentSpace.map φ).liftBaseChange L
        ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] KaehlerDifferential.D R U.extension.Ring x)) = _
      rw [LinearMap.liftBaseChange_tmul, one_smul, Algebra.Extension.CotangentSpace.map_tmul, map_one]
      rfl
    exact hL.trans hR.symm
  intro m
  induction m using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul b t =>
    have hb : b ⊗ₜ[K] t = b • ((1 : L) ⊗ₜ[K] t) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, map_smul, map_smul]
    clear hb
    congr 1
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul c ω =>
      have hc : (1 : L) ⊗ₜ[K] (c ⊗ₜ[U.extension.Ring] ω) =
          (algebraMap K L c) • ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] ω)) := by
        have h1 : c ⊗ₜ[U.extension.Ring] ω = c • ((1 : K) ⊗ₜ[U.extension.Ring] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul, map_smul]
      congr 1
      have hmem : ω ∈ Submodule.span U.extension.Ring
          (Set.range (KaehlerDifferential.D R U.extension.Ring)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction (p := fun ω _ =>
          ΦL ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] ω)) =
          ΦR ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] ω))) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨x, rfl⟩
        exact hgen x
      · simp
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]
      · intro r x _ hx
        have hsm : (1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] (r • x)) =
            (algebraMap K L (algebraMap U.extension.Ring K r)) •
              ((1 : L) ⊗ₜ[K] ((1 : K) ⊗ₜ[U.extension.Ring] x)) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
          have h2 : (algebraMap U.extension.Ring K r) ⊗ₜ[U.extension.Ring] x =
              (algebraMap U.extension.Ring K r) • ((1 : K) ⊗ₜ[U.extension.Ring] x) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm, map_smul, map_smul, hx]

/-- Missing input A (existence of `e₀`): the base-change comparison of ambient
differentials along `l`, transported along `k` and the immersions, satisfying
the affine check of `IsNormalizedLCIBaseChange` for the degree-zero factor.
TauCeti's `relativeDifferentialsBaseChangeIso` covers only cartesian squares
over an affine `Spec` base; the arbitrary-base form stated here, with its
affine characterization via `affineChartCotangentFactors`, is not in the
libraries. -/
private lemma exists_e0_isNormalized
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l) :
    ∃ e₀ : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≅
        (Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1),
      ∀ {R T K L : Type u} [CommRing R] [CommRing T] [CommRing K] [CommRing L]
        [Algebra R K] [Algebra T L] [Algebra R T] [Algebra K L] [Algebra R L]
        [IsScalarTower R T L] [IsScalarTower R K L]
        {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of T) ⟶ S'}
        [IsOpenImmersion aS] [IsOpenImmersion aS']
        (U : AffineLCIChartPresentation A (B := K) aS)
        (V : AffineLCIChartPresentation A' (B := L) aS')
        (φ : U.extension.Hom V.extension)
        (_ : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS)
        (_ : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient)
        (hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source),
        letI : IsOpenImmersion U.ambient := U.ambientOpen
        letI : IsOpenImmersion V.ambient := V.ambientOpen
        letI : IsClosedImmersion A.i := A.regular.1
        letI : IsClosedImmersion A'.i := A'.regular.1
        let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
          U.overBase U.cartesian
        let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
          V.overBase V.cartesian
        let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
        ((Scheme.Modules.pullback V.source).mapIso e₀ ≪≫ a'.1.exists.choose).hom =
          ((Scheme.Modules.pullbackComp V.source k).app
              ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
            (Scheme.Modules.pullbackCongr hW).app
              ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≪≫
            ((Scheme.Modules.pullbackComp ρ U.source).app
              ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))).symm ≪≫
            (Scheme.Modules.pullback ρ).mapIso (a.1.exists.choose) ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap K L))).app
              (ModuleCat.of K U.extension.CotangentSpace) ≪≫
            (tilde.functor (.of L)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := L)
                (ModuleCat.of K U.extension.CotangentSpace))).hom ≫
          (tilde.functor (.of L)).map
            (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)) := by
  obtain ⟨eAmb, heAmb_pull⟩ := exists_omega_baseChange_iso hl
  obtain ⟨e, _, he⟩ := lci_differential_affine_spec (gC := gC) A A' k l hl hi eAmb heAmb_pull
  exact ⟨e, he⟩

/-- An epimorphism from the pullback of a locally free sheaf of finite rank `r` to another
locally free sheaf of the same rank `r` is an isomorphism. -/
private lemma isIso_of_epi_same_rank_free_cover
    {W W' : Scheme.{u}} (k : W' ⟶ W) {E : W.Modules} {E' : W'.Modules}
    (r : ℕ)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ E.over U))
    (hE' : ∀ w : W', ∃ U : W'.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W'.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ E'.over U))
    (φ : (Scheme.Modules.pullback k).obj E ⟶ E') [Epi φ] :
    IsIso φ := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_of_forall_exists_iso_free_over
      E r fun w => by
        obtain ⟨U, hw, hiso⟩ := hE w
        exact ⟨U, hw, ULift.{u} (Fin r), ⟨Equiv.ulift⟩, hiso⟩
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback k).obj E) r :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.pullback_scheme k E r inferInstance
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E' r :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_of_forall_exists_iso_free_over
      E' r fun w => by
        obtain ⟨U, hw, hiso⟩ := hE' w
        exact ⟨U, hw, ULift.{u} (Fin r), ⟨Equiv.ulift⟩, hiso⟩
  exact Stacks.AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank φ r

/-- The comparison obtained from the inverse-image ideal passes every affine
degree-minus-one test. -/
private lemma lci_conormal_affine_spec
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (hi : IsPullback k A'.i A.i l) :
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion A'.i := A'.regular.1
    ∃ e₁ : (Scheme.Modules.pullback k).obj A.i.conormal.obj ≅ A'.i.conormal.obj,
      e₁.hom = (Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso hi.w).hom.app A.i.ker.sheaf ≫
        (Scheme.Modules.pullback A'.i).map
          (A.i.ker.pullbackSheafHom l ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hi.flip).symm)) ≫
        A'.i.conormalObjIsoPullbackKer.inv ∧
      IsNormalizedE1 (g := g) (gC := gC) A A' k l e₁ := by
  classical
  letI : IsClosedImmersion A.i := A.regular.1
  letI : IsClosedImmersion A'.i := A'.regular.1
  have hker : A'.i.ker = A.i.ker.comap l :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hi.flip
  let kerHom : (Scheme.Modules.pullback l).obj A.i.ker.sheaf ⟶ A'.i.ker.sheaf :=
    A.i.ker.pullbackSheafHom l ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hker.symm)
  haveI : Epi kerHom := epi_comp _ _
  let trans : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf) ≅
      (Scheme.Modules.pullback A'.i).obj ((Scheme.Modules.pullback l).obj A.i.ker.sheaf) :=
    (Scheme.Modules.pullbackComp k A.i).app A.i.ker.sheaf ≪≫
      (Scheme.Modules.pullbackCongr hi.w).app A.i.ker.sheaf ≪≫
      ((Scheme.Modules.pullbackComp A'.i l).app A.i.ker.sheaf).symm
  let rawE1 : (Scheme.Modules.pullback k).obj A.i.conormal.obj ⟶ A'.i.conormal.obj :=
    (Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom ≫
      trans.hom ≫
      (Scheme.Modules.pullback A'.i).map kerHom ≫
      A'.i.conormalObjIsoPullbackKer.inv
  have hEpiRaw : Epi rawE1 := by
    have h1 : Epi ((Scheme.Modules.pullback A'.i).map kerHom) := Functor.map_epi _ _
    have h2 : Epi A'.i.conormalObjIsoPullbackKer.inv :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv A'.i.conormalObjIsoPullbackKer)
    have h3 : Epi ((Scheme.Modules.pullback A'.i).map kerHom ≫
        A'.i.conormalObjIsoPullbackKer.inv) := @epi_comp _ _ _ _ _ _ h1 _ h2
    have h4 : Epi trans.hom := @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom trans)
    have h5 : Epi (trans.hom ≫ (Scheme.Modules.pullback A'.i).map kerHom ≫
        A'.i.conormalObjIsoPullbackKer.inv) := @epi_comp _ _ _ _ _ _ h4 _ h3
    have h6 : Epi ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom) :=
      @IsIso.epi_of_iso _ _ _ _ _
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom A.i.conormalObjIsoPullbackKer))
    exact @epi_comp _ _ _ _ _ _ h6 _ h5
  haveI : Epi rawE1 := hEpiRaw
  haveI : IsIso rawE1 :=
    isIso_of_epi_same_rank_free_cover k (A.d - 1) A.conormalRank (hd ▸ A'.conormalRank) rawE1
  let e₁ : (Scheme.Modules.pullback k).obj A.i.conormal.obj ≅ A'.i.conormal.obj := asIso rawE1
  refine ⟨e₁, rfl, ?_⟩
  intro R T K L _ _ _ _ _ _ _ _ _ _ _ aS aS' _ _ U V φ hS hP hW
  letI : IsOpenImmersion U.ambient := U.ambientOpen
  letI : IsOpenImmersion V.ambient := V.ambientOpen
  let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
    U.overBase U.cartesian
  let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
    V.overBase V.cartesian
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let α := a.2.choose_spec.exists.choose
  let α' := a'.2.choose_spec.exists.choose
  let hV_k_to_ρU :
      (Scheme.Modules.pullback V.source).obj
        ((Scheme.Modules.pullback k).obj A.i.conormal.obj) ≅
      (Scheme.Modules.pullback ρ).obj
        ((Scheme.Modules.pullback U.source).obj A.i.conormal.obj) :=
    (Scheme.Modules.pullbackComp V.source k).app A.i.conormal.obj ≪≫
      (Scheme.Modules.pullbackCongr hW).app A.i.conormal.obj ≪≫
      ((Scheme.Modules.pullbackComp ρ U.source).app A.i.conormal.obj).symm
  let isoDom : (Scheme.Modules.pullback V.source).obj
      ((Scheme.Modules.pullback k).obj A.i.conormal.obj) ≅
      tilde (ModuleCat.of L (L ⊗[K] U.extension.Cotangent)) :=
    hV_k_to_ρU ≪≫
      (Scheme.Modules.pullback ρ).mapIso α ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app
        (ModuleCat.of K U.extension.Cotangent) ≪≫
      (tilde.functor (.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of K U.extension.Cotangent))
  change ((Scheme.Modules.pullback V.source).mapIso e₁ ≪≫ α').hom =
    isoDom.hom ≫ (tilde.functor (.of L)).map
      (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L))
  suffices hmain : isoDom.inv ≫ ((Scheme.Modules.pullback V.source).mapIso e₁ ≪≫ α').hom =
      (tilde.functor (.of L)).map
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L)) by
    exact (Iso.hom_inv_id_assoc isoDom _).symm.trans (congrArg (isoDom.hom ≫ ·) hmain)
  let M_dom : ModuleCat.{u} (CommRingCat.of L) :=
    ModuleCat.of L (L ⊗[K] U.extension.Cotangent)
  let M_tgt : ModuleCat.{u} (CommRingCat.of L) :=
    ModuleCat.of L V.extension.Cotangent
  let lhsMor : tilde M_dom ⟶ tilde M_tgt :=
    isoDom.inv ≫ ((Scheme.Modules.pullback V.source).mapIso e₁ ≪≫ α').hom
  let rhsMor : tilde M_dom ⟶ tilde M_tgt :=
    (tilde.functor (.of L)).map
      (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L))
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext (R := CommRingCat.of L) (M := M_dom)
  let ΦL : M_dom ⟶ moduleSpecΓFunctor.obj (tilde M_tgt) :=
    (tilde.adjunction (R := CommRingCat.of L)).homEquiv M_dom (tilde M_tgt) lhsMor
  let ΦR : M_dom ⟶ moduleSpecΓFunctor.obj (tilde M_tgt) :=
    (tilde.adjunction (R := CommRingCat.of L)).homEquiv M_dom (tilde M_tgt) rhsMor
  change ∀ m : M_dom, ΦL m = ΦR m
  have hgen : ∀ x : U.extension.ker,
      ΦL ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) =
      ΦR ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
    intro x
    let UU := U.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of U.extension.Ring)).Opens)
    let VV := V.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of V.extension.Ring)).Opens)
    let eU := (U.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of U.extension.Ring)).commRingCatIsoToRingEquiv
    let eV := (V.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of V.extension.Ring)).commRingCatIsoToRingEquiv
    have hUU : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (U.source ≫ A.i) ⁻¹ᵁ UU := by
      rw [U.cartesian.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap U.extension.Ring K))) ⁻¹ᵁ
        (U.ambient ⁻¹ᵁ (U.ambient ''ᵁ ⊤))
      rw [U.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
    have hVV : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ (V.source ≫ A'.i) ⁻¹ᵁ VV := by
      rw [V.cartesian.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) ⁻¹ᵁ
        (V.ambient ⁻¹ᵁ (V.ambient ''ᵁ ⊤))
      rw [V.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
    have hVV_l : VV ≤ l ⁻¹ᵁ UU := by
      rintro z ⟨y, -, rfl⟩
      change l.base (V.ambient.base y) ∈ UU
      have hy : l.base (V.ambient.base y) =
          U.ambient.base ((Spec.map (CommRingCat.ofHom φ.toRingHom)).base y) :=
        congrArg (fun m : _ ⟶ A.P => m.base y) hP
      rw [hy]
      exact ⟨_, trivial, rfl⟩
    let sx : Γ(A.i.ker.sheaf, UU) := A.i.ker.sectionMk (eU.symm x.1) (a.2.choose x)
    let sU_ker : Γ((Scheme.Modules.pullback U.source).obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf), ⊤) :=
      ((Scheme.Modules.pullbackComp U.source A.i).inv.app A.i.ker.sheaf).app ⊤
        ((U.source ≫ A.i).pullbackSectionsLE A.i.ker.sheaf UU ⊤ hUU sx)
    let sU : Γ((Scheme.Modules.pullback U.source).obj A.i.conormal.obj, ⊤) :=
      ((Scheme.Modules.pullback U.source).map A.i.conormalObjIsoPullbackKer.inv).app ⊤ sU_ker
    let sV := hV_k_to_ρU.inv.app ⊤ (ρ.pullbackSections _ ⊤ sU)
    have hα_sU : α.hom.app ⊤ sU =
        tilde.toOpen (R := CommRingCat.of K) (ModuleCat.of K U.extension.Cotangent) ⊤
          (Algebra.Extension.Cotangent.mk x) := by
      dsimp only [sU, sU_ker]
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      exact a.2.choose_spec.exists.choose_spec x
    have hisoDom_sV : isoDom.hom.app ⊤ sV =
        tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
          ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) := by
      have hc := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ (ρ.pullbackSections _ ⊤ sU))
        hV_k_to_ρU.inv_hom_id
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      change (((tilde.functor (.of L)).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of K U.extension.Cotangent)).hom).app ⊤)
        ((((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap K L))).app
              (ModuleCat.of K U.extension.Cotangent)).hom.app ⊤)
          (((Scheme.Modules.pullback ρ).map α.hom).app ⊤ (hV_k_to_ρU.hom.app ⊤ sV))) = _
      rw [hc]
      have hnat : ((Scheme.Modules.pullback ρ).map α.hom).app ⊤ (ρ.pullbackSections _ ⊤ sU) =
          ρ.pullbackSections _ ⊤ (α.hom.app ⊤ sU) := by
        erw [← Scheme.Hom.pullbackSectionsLE_top ρ, Scheme.Hom.pullbackSectionsLE_naturality,
          Scheme.Hom.pullbackSectionsLE_top]
      erw [hnat, hα_sU]
      have h2 := TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
        (CommRingCat.ofHom (algebraMap K L)) (ModuleCat.of K U.extension.Cotangent)
        (Algebra.Extension.Cotangent.mk x)
      erw [Scheme.Hom.pullbackSections_apply, h2]
      have tilde_map_toOpen {M1 M2 : ModuleCat.{u} (CommRingCat.of L)} (ψ : M1 ⟶ M2) (m : M1) :
          ((tilde.functor (.of L)).map ψ).app ⊤ (tilde.toOpen M1 ⊤ m) = tilde.toOpen M2 ⊤ (ψ m) :=
        congrArg (fun g : M1 ⟶ _ => g m) (tilde.toOpen_map_app ψ ⊤)
      erw [tilde_map_toOpen]
      erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
    have hinv_sV : isoDom.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
        ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)) = sV := by
      rw [← hisoDom_sV]
      have hc := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ sV) isoDom.hom_inv_id
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      exact hc
    have hl_app : l.appLE UU VV hVV_l (eU.symm x.1) = eV.symm (φ.toRingHom x.1) :=
      ambient_appLE_eq hP hVV_l x.1
    let yV : V.extension.ker := ⟨φ.toRingHom x.1, by
      show algebraMap V.extension.Ring L (φ.toRingHom x.1) = 0
      rw [φ.algebraMap_toRingHom]
      have hx0 : algebraMap U.extension.Ring K x.1 = 0 := x.2
      rw [hx0, map_zero]⟩
    have hIy : eV.symm yV.1 ∈ A'.i.ker.sections VV := a'.2.choose yV
    have hkerHom_pull : kerHom.app VV (l.pullbackSectionsLE A.i.ker.sheaf UU VV hVV_l sx) =
        A'.i.ker.sectionMk (eV.symm yV.1) hIy := by
      apply A'.i.ker.sheafι_app_injective
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
      have hcomm_ι : kerHom ≫ A'.i.ker.sheafι =
          A.i.ker.pullbackSheafHom l ≫ (A.i.ker.comap l).sheafι := by
        have heq : ∀ {J₁ J₂ : A'.P.IdealSheafData} (h : J₁ = J₂),
            eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ J₂.sheafι = J₁.sheafι := by
          rintro J₁ _ rfl; exact Category.id_comp _
        exact (Category.assoc (A.i.ker.pullbackSheafHom l)
          (eqToHom (congrArg Scheme.IdealSheafData.sheaf hker.symm)) A'.i.ker.sheafι).trans
          (congrArg (A.i.ker.pullbackSheafHom l ≫ ·) (heq hker.symm))
      have h1 : A'.i.ker.sheafι.app VV
          (kerHom.app VV (l.pullbackSectionsLE A.i.ker.sheaf UU VV hVV_l sx)) =
          (A.i.ker.comap l).sheafι.app VV
            ((A.i.ker.pullbackSheafHom l).app VV
              (l.pullbackSectionsLE A.i.ker.sheaf UU VV hVV_l sx)) :=
        congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f VV
          (l.pullbackSectionsLE A.i.ker.sheaf UU VV hVV_l sx)) hcomm_ι
      rw [h1]
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      have hnat := (A.i.ker.pullbackSheafHom l).mapPresheaf.naturality_apply (homOfLE hVV_l).op
        (((Scheme.Modules.pullbackPushforwardAdjunction l).unit.app A.i.ker.sheaf).app UU sx)
      simp only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op] at hnat
      rw [hnat, Scheme.IdealSheafData.sheafι_app_map,
        Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
        Scheme.IdealSheafData.sheafι_app_sectionMk]
      change l.appLE UU VV hVV_l (A.i.ker.sheafι.app UU sx) = eV.symm (φ.toRingHom x.1)
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
      exact hl_app
    let hV_k_to_ρU_ker :
        (Scheme.Modules.pullback V.source).obj
          ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf)) ≅
        (Scheme.Modules.pullback ρ).obj
          ((Scheme.Modules.pullback U.source).obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf)) :=
      (Scheme.Modules.pullbackComp V.source k).app ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf) ≪≫
        (Scheme.Modules.pullbackCongr hW).app ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf) ≪≫
        ((Scheme.Modules.pullbackComp ρ U.source).app ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf)).symm
    let sV_ker := hV_k_to_ρU_ker.inv.app ⊤ (ρ.pullbackSections _ ⊤ sU_ker)
    have hcon_sV : ((Scheme.Modules.pullback V.source).map
        ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom)).app ⊤ sV = sV_ker := by
      have hnat_inv : hV_k_to_ρU.inv ≫
          (Scheme.Modules.pullback V.source).map ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom) =
          (Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullback U.source).map A.i.conormalObjIsoPullbackKer.hom) ≫
            hV_k_to_ρU_ker.inv := by
        dsimp only [hV_k_to_ρU, hV_k_to_ρU_ker, Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Iso.app_inv]
        simp only [Category.assoc]
        have n1 := (Scheme.Modules.pullbackComp V.source k).inv.naturality A.i.conormalObjIsoPullbackKer.hom
        have n2 := (Scheme.Modules.pullbackCongr hW).inv.naturality A.i.conormalObjIsoPullbackKer.hom
        have n3 := (Scheme.Modules.pullbackComp ρ U.source).hom.naturality A.i.conormalObjIsoPullbackKer.hom
        change (Scheme.Modules.pullbackComp ρ U.source).hom.app _ ≫
            (Scheme.Modules.pullbackCongr hW).inv.app _ ≫
            (Scheme.Modules.pullbackComp V.source k).inv.app _ ≫
            ((Scheme.Modules.pullback k ⋙ Scheme.Modules.pullback V.source).map A.i.conormalObjIsoPullbackKer.hom) =
          ((Scheme.Modules.pullback U.source ⋙ Scheme.Modules.pullback ρ).map A.i.conormalObjIsoPullbackKer.hom) ≫
            (Scheme.Modules.pullbackComp ρ U.source).hom.app _ ≫
            (Scheme.Modules.pullbackCongr hW).inv.app _ ≫
            (Scheme.Modules.pullbackComp V.source k).inv.app _
        rw [← n1, ← reassoc_of% n2, ← reassoc_of% n3]
      have happ :
          ((Scheme.Modules.pullback V.source).map
            ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom)).app ⊤ sV =
          hV_k_to_ρU_ker.inv.app ⊤
            (((Scheme.Modules.pullback ρ).map
              ((Scheme.Modules.pullback U.source).map A.i.conormalObjIsoPullbackKer.hom)).app ⊤
                (ρ.pullbackSections _ ⊤ sU)) :=
        congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ (ρ.pullbackSections _ ⊤ sU)) hnat_inv
      rw [happ]
      refine congrArg (hV_k_to_ρU_ker.inv.app ⊤) ?_
      rw [← Scheme.Hom.pullbackSectionsLE_top ρ, Scheme.Hom.pullbackSectionsLE_naturality,
        Scheme.Hom.pullbackSectionsLE_top]
      refine congrArg (ρ.pullbackSections _ ⊤) ?_
      dsimp only [sU]
      have hc := congrArg (fun f : _ ⟶ _ => Scheme.Modules.Hom.app f ⊤ sU_ker)
        ((Scheme.Modules.pullback U.source).mapIso A.i.conormalObjIsoPullbackKer).inv_hom_id
      dsimp only [Functor.mapIso_hom, Functor.mapIso_inv] at hc
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
      exact hc
    have htrans_sV := pullback_trans_sV hi.w hW A.i.ker.sheaf UU VV hVV_l hUU hVV sx
    have he1_sV : ((Scheme.Modules.pullback V.source).map rawE1).app ⊤ sV =
        ((Scheme.Modules.pullback V.source).map A'.i.conormalObjIsoPullbackKer.inv).app ⊤
          (((Scheme.Modules.pullbackComp V.source A'.i).inv.app A'.i.ker.sheaf).app ⊤
            ((V.source ≫ A'.i).pullbackSectionsLE A'.i.ker.sheaf VV ⊤ hVV
              (A'.i.ker.sectionMk (eV.symm yV.1) hIy))) := by
      have hsplit : (Scheme.Modules.pullback V.source).map rawE1 =
          (Scheme.Modules.pullback V.source).map
            ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom) ≫
          (Scheme.Modules.pullback V.source).map trans.hom ≫
          (Scheme.Modules.pullback V.source).map ((Scheme.Modules.pullback A'.i).map kerHom) ≫
          (Scheme.Modules.pullback V.source).map A'.i.conormalObjIsoPullbackKer.inv :=
        (Functor.map_comp (Scheme.Modules.pullback V.source) _ _).trans
          (congrArg (_ ≫ ·)
            ((Functor.map_comp (Scheme.Modules.pullback V.source) _ _).trans
              (congrArg (_ ≫ ·) (Functor.map_comp (Scheme.Modules.pullback V.source) _ _))))
      rw [hsplit]
      change ((Scheme.Modules.pullback V.source).map A'.i.conormalObjIsoPullbackKer.inv).app ⊤
        (((Scheme.Modules.pullback V.source).map ((Scheme.Modules.pullback A'.i).map kerHom)).app ⊤
          (((Scheme.Modules.pullback V.source).map trans.hom).app ⊤
            (((Scheme.Modules.pullback V.source).map
              ((Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom)).app ⊤ sV))) = _
      rw [hcon_sV]
      erw [htrans_sV]
      refine congrArg (((Scheme.Modules.pullback V.source).map A'.i.conormalObjIsoPullbackKer.inv).app ⊤) ?_
      exact (pullbackComp_inv_naturality_app V.source A'.i kerHom ⊤ _).trans
        (congrArg (((Scheme.Modules.pullbackComp V.source A'.i).inv.app A'.i.ker.sheaf).app ⊤)
          (by rw [Scheme.Hom.pullbackSectionsLE_naturality, hkerHom_pull]))
    have hL : ΦL ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) =
        tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤ (Algebra.Extension.Cotangent.mk yV) := by
      change α'.hom.app ⊤ (((Scheme.Modules.pullback V.source).map rawE1).app ⊤
        (isoDom.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤
          ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x)))) = _
      rw [hinv_sV, he1_sV]
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      exact a'.2.choose_spec.exists.choose_spec yV
    have hR : ΦR ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) =
        tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤ (Algebra.Extension.Cotangent.mk yV) := by
      change rhsMor.app ⊤ (tilde.toOpen (R := CommRingCat.of L) M_dom ⊤ _) = _
      have tilde_map_toOpen {M1 M2 : ModuleCat.{u} (CommRingCat.of L)} (ψ : M1 ⟶ M2) (m : M1) :
          ((tilde.functor (.of L)).map ψ).app ⊤ (tilde.toOpen M1 ⊤ m) = tilde.toOpen M2 ⊤ (ψ m) :=
        congrArg (fun g : M1 ⟶ _ => g m) (tilde.toOpen_map_app ψ ⊤)
      erw [tilde_map_toOpen]
      refine congrArg (tilde.toOpen (R := CommRingCat.of L) M_tgt ⊤) ?_
      change (Algebra.Extension.Cotangent.map φ).liftBaseChange L
        ((1 : L) ⊗ₜ[K] Algebra.Extension.Cotangent.mk x) = _
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    exact hL.trans hR.symm
  intro m
  induction m using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul b t =>
    have hb : b ⊗ₜ[K] t = b • ((1 : L) ⊗ₜ[K] t) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, map_smul, map_smul]
    congr 1
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective t
    exact hgen x

/-- Missing input B (existence of `e₁`): the conormal base-change comparison
along `l` for `hi`, transported along `k`, satisfying the affine check of
`IsNormalizedLCIBaseChange` for the degree-minus-one factor, characterized on
ideal classes by `affineChartCotangentFactors`. -/
private lemma exists_e1_isNormalized
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l) :
    ∃ e₁ : (Scheme.Modules.pullback k).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≅
      (@Scheme.Hom.conormal _ _ A'.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj,
      ∀ {R T K L : Type u} [CommRing R] [CommRing T] [CommRing K] [CommRing L]
        [Algebra R K] [Algebra T L] [Algebra R T] [Algebra K L] [Algebra R L]
        [IsScalarTower R T L] [IsScalarTower R K L]
        {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of T) ⟶ S'}
        [IsOpenImmersion aS] [IsOpenImmersion aS']
        (U : AffineLCIChartPresentation A (B := K) aS)
        (V : AffineLCIChartPresentation A' (B := L) aS')
        (φ : U.extension.Hom V.extension)
        (_ : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS)
        (_ : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient)
        (hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source),
        letI : IsOpenImmersion U.ambient := U.ambientOpen
        letI : IsOpenImmersion V.ambient := V.ambientOpen
        letI : IsClosedImmersion A.i := A.regular.1
        letI : IsClosedImmersion A'.i := A'.regular.1
        let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source
          U.overBase U.cartesian
        let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
          V.overBase V.cartesian
        let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
        ((Scheme.Modules.pullback V.source).mapIso e₁ ≪≫ a'.2.choose_spec.exists.choose).hom =
          ((Scheme.Modules.pullbackComp V.source k).app
              ((@Scheme.Hom.conormal _ _ A.i
                (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≪≫
            (Scheme.Modules.pullbackCongr hW).app
              ((@Scheme.Hom.conormal _ _ A.i
                (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≪≫
            ((Scheme.Modules.pullbackComp ρ U.source).app
              ((@Scheme.Hom.conormal _ _ A.i
                (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)).symm ≪≫
            (Scheme.Modules.pullback ρ).mapIso (a.2.choose_spec.exists.choose) ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap K L))).app
              (ModuleCat.of K U.extension.Cotangent) ≪≫
            (tilde.functor (.of L)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := L)
                (ModuleCat.of K U.extension.Cotangent))).hom ≫
          (tilde.functor (.of L)).map
            (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L)) := by
  obtain ⟨e, _, he⟩ := lci_conormal_affine_spec (g := g) (gC := gC) A A' k l hd hi
  exact ⟨e, he⟩

/-- Missing input C (comparison isomorphisms and quasi-coherence): the exterior
pullback comparisons at the conormal (for `hn`) and at the ambient differentials
(for the determinant), quasi-coherence of the conormal exterior power, the
internal-hom pullback comparison at the unit, and the oplax-monoidal comparison
of pullback on the determinant factors are all isomorphisms. The conormal and
ambient terms are finite locally free (regular immersion of smooth ambient,
constant conormal rank), so the exterior comparisons are isomorphisms. -/
private lemma isos_isNormalizedLCIBaseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l) :
    ∃ _hq : ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)).IsQuasicoherent,
      letI : Closed (C := A.W.Modules) ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)) :=
      MonoidalClosed.closed (C := A.W.Modules)
        ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
          ((@Scheme.Hom.conormal _ _ A.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj));
      IsIso ((Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)) ∧
      IsIso ((Scheme.Modules.pullbackExteriorPowerComparison k A.d).app
        ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1))) ∧
      IsIso (((Scheme.Modules.pullback k).ihomComparison
          ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
            ((@Scheme.Hom.conormal _ _ A.i
              (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj))).app
        (𝟙_ A.W.Modules)) ∧
      IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k)
        ((SheafOfModules.exteriorPower A.W.sheaf A.d).obj
          ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)))
        ((ihom ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
            ((@Scheme.Hom.conormal _ _ A.i
              (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj))).obj
          (𝟙_ A.W.Modules))) := by
  classical
  letI := hf
  letI := hf'
  choose U hUmem hUiso using A.conormalRank
  have hfree : Scheme.Modules.isFiniteLocallyFree A.W
      ((@Scheme.Hom.conormal _ _ A.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) := by
    refine (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover _).mpr ?_
    exact ⟨Scheme.Cover.mkOfCovers A.W (fun w => (U w)) (fun w => (U w).ι)
      (fun w => ⟨w, ⟨w, hUmem w⟩, rfl⟩) (fun w => inferInstance),
      fun w => ⟨ULift (Fin (A.d - 1)), inferInstance,
        ⟨((Scheme.Modules.restrictFunctorIsoPullback (U w).ι).app _).symm ≪≫
          Scheme.Modules.restrictIsoFreeOfOverIsoFree _ (U w) (hUiso w).some.symm⟩⟩⟩
  have hNfree : Scheme.Modules.isFiniteLocallyFree A.W
      ((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj)) :=
    SheafOfModules.isFiniteLocallyFree_exteriorPower (R := A.W.sheaf) _ _ hfree
  haveI := hNfree
  letI : (Scheme.Modules.pullback k).Braided := inferInstance
  letI : (Scheme.Modules.pullback k).Monoidal := inferInstance
  refine ⟨Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hNfree,
    inferInstance, inferInstance, ?_, ?_⟩
  · convert ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso
        ⟨_, hNfree⟩ k).app (𝟙_ A.W.Modules)).isIso_hom using 2
    exact (congrArg (fun α => α.app (𝟙_ A.W.Modules))
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso_hom
        (E := ⟨_, hNfree⟩) (f := k))).symm
  · exact ⟨CategoryTheory.Functor.LaxMonoidal.μ (Scheme.Modules.pullback k) _ _,
      @CategoryTheory.Functor.Monoidal.δ_μ _ _ _ _ _ _ (Scheme.Modules.pullback k) inferInstance _ _,
      @CategoryTheory.Functor.Monoidal.μ_δ _ _ _ _ _ _ (Scheme.Modules.pullback k) inferInstance _ _⟩

/-- Compatible affine presentations covering a point of `A'.W` for a base-change pair of charts. -/
private lemma exists_compatible_affine_presentations_at
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l) (x : A'.W) :
    ∃ (R T K L : Type u) (_ : CommRing R) (_ : CommRing T) (_ : CommRing K) (_ : CommRing L)
      (_ : Algebra R K) (_ : Algebra T L) (_ : Algebra R T) (_ : Algebra K L) (_ : Algebra R L)
      (_ : IsScalarTower R T L) (_ : IsScalarTower R K L)
      (aS : Spec (CommRingCat.of R) ⟶ S) (aS' : Spec (CommRingCat.of T) ⟶ S')
      (_ : IsOpenImmersion aS) (_ : IsOpenImmersion aS')
      (U : AffineLCIChartPresentation A (B := K) aS)
      (V : AffineLCIChartPresentation A' (B := L) aS')
      (φ : U.extension.Hom V.extension),
      aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS ∧
      V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient ∧
      V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source ∧
      letI : IsOpenImmersion V.source := V.sourceOpen
      x ∈ V.source.opensRange := by
  classical
  letI : SmoothOfRelativeDimension A.d A.p := A.smooth
  letI : SmoothOfRelativeDimension A'.d A'.p := A'.smooth
  letI : IsClosedImmersion A.i := A.regular.1
  letI : IsClosedImmersion A'.i := A'.regular.1
  let s' : S' := A'.p.base (A'.i.base x)
  let s : S := g.base s'
  have hs_eq : A.p.base (A.i.base (k.base x)) = s := by
    have h1 : (k ≫ A.i ≫ A.p).base x = (A'.i ≫ A'.p ≫ g).base x := by
      rw [← Category.assoc, hi.w, Category.assoc, hl.w]
    exact h1
  obtain ⟨_, ⟨U_S, hUS, rfl⟩, hsUS, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  obtain ⟨_, ⟨U_S', hUS', rfl⟩, hs'US', hUS'_le⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show s' ∈ g ⁻¹ᵁ U_S from hsUS) (g ⁻¹ᵁ U_S).isOpen
  replace hUS'_le : U_S' ≤ g ⁻¹ᵁ U_S := hUS'_le
  let R := Γ(S, U_S)
  let T := Γ(S', U_S')
  let aS : Spec (CommRingCat.of R) ⟶ S := hUS.fromSpec
  let aS' : Spec (CommRingCat.of T) ⟶ S' := hUS'.fromSpec
  haveI : IsOpenImmersion aS := hUS.isOpenImmersion_fromSpec
  haveI : IsOpenImmersion aS' := hUS'.isOpenImmersion_fromSpec
  letI : Algebra R T := (g.appLE U_S U_S' hUS'_le).hom.toAlgebra
  have hS : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS :=
    (IsAffineOpen.SpecMap_appLE_fromSpec g hUS hUS' hUS'_le).symm
  obtain ⟨_, ⟨U_P, hUP, rfl⟩, hxUP, hUP_le⟩ :=
    A.P.isBasis_affineOpens.exists_subset_of_mem_open
      (show A.i.base (k.base x) ∈ A.p ⁻¹ᵁ U_S from by
        change A.p.base (A.i.base (k.base x)) ∈ U_S; rw [hs_eq]; exact hsUS)
      (A.p ⁻¹ᵁ U_S).isOpen
  replace hUP_le : U_P ≤ A.p ⁻¹ᵁ U_S := hUP_le
  haveI : IsOpenImmersion hUP.fromSpec := hUP.isOpenImmersion_fromSpec
  let P_R := Γ(A.P, U_P)
  letI : Algebra R P_R := (A.p.appLE U_S U_P hUP_le).hom.toAlgebra
  have hUP_over : hUP.fromSpec ≫ A.p = Spec.map (CommRingCat.ofHom (algebraMap R P_R)) ≫ aS :=
    (IsAffineOpen.SpecMap_appLE_fromSpec A.p hUS hUP hUP_le).symm
  have hsm_PR : Algebra.Smooth R P_R := by
    have hsm_ap : SmoothOfRelativeDimension A.d (hUP.fromSpec ≫ A.p) := by
      have h := (inferInstance : SmoothOfRelativeDimension (0 + A.d) (hUP.fromSpec ≫ A.p))
      simpa using h
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R P_R))) (𝟙 _)
        aS (hUP.fromSpec ≫ A.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) aS (hUP.fromSpec ≫ A.p)
        (by rw [Category.id_comp, hUP_over]) ?_
      rw [hUP_over, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
      ext z; simp [Scheme.Hom.opensRange]
    haveI : SmoothOfRelativeDimension A.d (Spec.map (CommRingCat.ofHom (algebraMap R P_R))) :=
      MorphismProperty.of_isPullback hpb.flip hsm_ap
    haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R P_R))) :=
      SmoothOfRelativeDimension.smooth A.d _
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance)
  let U_W : A.W.Opens := A.i ⁻¹ᵁ U_P
  have hUW : IsAffineOpen U_W := hUP.preimage A.i
  haveI : IsOpenImmersion hUW.fromSpec := hUW.isOpenImmersion_fromSpec
  let K := Γ(A.W, U_W)
  let pA_to_K : P_R →+* K := (A.i.app U_P).hom
  have hpA_surj : Function.Surjective pA_to_K := A.i.app_surjective U_P hUP
  letI : Algebra R K := (pA_to_K.comp (algebraMap R P_R)).toAlgebra
  let pA_alg : P_R →ₐ[R] K := { toRingHom := pA_to_K, commutes' := fun _ => rfl }
  have hAi_sq : hUW.fromSpec ≫ A.i = Spec.map (CommRingCat.ofHom pA_to_K) ≫ hUP.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec A.i hUP hUW le_rfl).symm
    simpa [pA_to_K, Scheme.Hom.app_eq_appLE] using h1
  let U : AffineLCIChartPresentation A (B := K) aS :=
    { extension := Algebra.Extension.ofSurjective pA_alg hpA_surj
      smooth := hsm_PR
      ambient := hUP.fromSpec
      ambientOpen := hUP.isOpenImmersion_fromSpec
      source := hUW.fromSpec
      sourceOpen := hUW.isOpenImmersion_fromSpec
      overBase := hUP_over
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pA_to_K))
        hUW.fromSpec hUP.fromSpec A.i hAi_sq
        (by rw [hUP.opensRange_fromSpec, hUW.opensRange_fromSpec])).flip }
  have hx_lUP : A'.i.base x ∈ l ⁻¹ᵁ U_P := by
    change l.base (A'.i.base x) ∈ U_P
    have h1 : l.base (A'.i.base x) = A.i.base (k.base x) :=
      congrArg (fun m : A'.W ⟶ A.P => m.base x) hi.w.symm
    rw [h1]; exact hxUP
  obtain ⟨_, ⟨V_P, hVP, rfl⟩, hxVP, hVP_le⟩ :=
    A'.P.isBasis_affineOpens.exists_subset_of_mem_open
      (show A'.i.base x ∈ (l ⁻¹ᵁ U_P) ⊓ (A'.p ⁻¹ᵁ U_S') from ⟨hx_lUP, hs'US'⟩)
      ((l ⁻¹ᵁ U_P) ⊓ (A'.p ⁻¹ᵁ U_S')).isOpen
  replace hVP_le : V_P ≤ (l ⁻¹ᵁ U_P) ⊓ (A'.p ⁻¹ᵁ U_S') := hVP_le
  have hVP_le_P : V_P ≤ l ⁻¹ᵁ U_P := hVP_le.trans inf_le_left
  have hVP_le_S' : V_P ≤ A'.p ⁻¹ᵁ U_S' := hVP_le.trans inf_le_right
  haveI : IsOpenImmersion hVP.fromSpec := hVP.isOpenImmersion_fromSpec
  let P_T := Γ(A'.P, V_P)
  letI : Algebra T P_T := (A'.p.appLE U_S' V_P hVP_le_S').hom.toAlgebra
  have hVP_over : hVP.fromSpec ≫ A'.p = Spec.map (CommRingCat.ofHom (algebraMap T P_T)) ≫ aS' :=
    (IsAffineOpen.SpecMap_appLE_fromSpec A'.p hUS' hVP hVP_le_S').symm
  have hsm_PT : Algebra.Smooth T P_T := by
    have hsm_ap' : SmoothOfRelativeDimension A'.d (hVP.fromSpec ≫ A'.p) := by
      have h := (inferInstance : SmoothOfRelativeDimension (0 + A'.d) (hVP.fromSpec ≫ A'.p))
      simpa using h
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap T P_T))) (𝟙 _)
        aS' (hVP.fromSpec ≫ A'.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) aS' (hVP.fromSpec ≫ A'.p)
        (by rw [Category.id_comp, hVP_over]) ?_
      rw [hVP_over, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
      ext z; simp [Scheme.Hom.opensRange]
    haveI : SmoothOfRelativeDimension A'.d (Spec.map (CommRingCat.ofHom (algebraMap T P_T))) :=
      MorphismProperty.of_isPullback hpb.flip hsm_ap'
    haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap T P_T))) :=
      SmoothOfRelativeDimension.smooth A'.d _
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp inferInstance)
  let V_W : A'.W.Opens := A'.i ⁻¹ᵁ V_P
  have hVW : IsAffineOpen V_W := hVP.preimage A'.i
  haveI : IsOpenImmersion hVW.fromSpec := hVW.isOpenImmersion_fromSpec
  let L := Γ(A'.W, V_W)
  let pA'_to_L : P_T →+* L := (A'.i.app V_P).hom
  have hpA'_surj : Function.Surjective pA'_to_L := A'.i.app_surjective V_P hVP
  letI : Algebra T L := (pA'_to_L.comp (algebraMap T P_T)).toAlgebra
  let pA'_alg : P_T →ₐ[T] L := { toRingHom := pA'_to_L, commutes' := fun _ => rfl }
  have hA'i_sq : hVW.fromSpec ≫ A'.i = Spec.map (CommRingCat.ofHom pA'_to_L) ≫ hVP.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec A'.i hVP hVW le_rfl).symm
    simpa [pA'_to_L, Scheme.Hom.app_eq_appLE] using h1
  let V : AffineLCIChartPresentation A' (B := L) aS' :=
    { extension := Algebra.Extension.ofSurjective pA'_alg hpA'_surj
      smooth := hsm_PT
      ambient := hVP.fromSpec
      ambientOpen := hVP.isOpenImmersion_fromSpec
      source := hVW.fromSpec
      sourceOpen := hVW.isOpenImmersion_fromSpec
      overBase := hVP_over
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pA'_to_L))
        hVW.fromSpec hVP.fromSpec A'.i hA'i_sq
        (by rw [hVP.opensRange_fromSpec, hVW.opensRange_fromSpec])).flip }
  have hVW_le : V_W ≤ k ⁻¹ᵁ U_W := by
    intro w hw
    change A.i.base (k.base w) ∈ U_P
    have h1 : A.i.base (k.base w) = l.base (A'.i.base w) :=
      congrArg (fun m : A'.W ⟶ A.P => m.base w) hi.w
    rw [h1]
    exact hVP_le_P hw
  letI : Algebra K L := (k.appLE U_W V_W hVW_le).hom.toAlgebra
  letI : Algebra R L := ((algebraMap T L).comp (algebraMap R T)).toAlgebra
  haveI : IsScalarTower R T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source :=
    (IsAffineOpen.SpecMap_appLE_fromSpec k hUW hVW hVW_le).symm
  let φRing : P_R →+* P_T := (l.appLE U_P V_P hVP_le_P).hom
  have hP : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φRing) ≫ U.ambient :=
    (IsAffineOpen.SpecMap_appLE_fromSpec l hUP hVP hVP_le_P).symm
  have hφ_alg : ∀ r : R, φRing (algebraMap R P_R r) = algebraMap T P_T (algebraMap R T r) := by
    intro r
    have hSpec : Spec.map (CommRingCat.ofHom (φRing.comp (algebraMap R P_R))) ≫ aS =
        Spec.map (CommRingCat.ofHom ((algebraMap T P_T).comp (algebraMap R T))) ≫ aS := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc, ← hUP_over, ← hS, ← Category.assoc, ← Category.assoc,
        ← hVP_over]
      change (Spec.map (CommRingCat.ofHom φRing) ≫ U.ambient) ≫ A.p = (V.ambient ≫ A'.p) ≫ g
      exact (congrArg (· ≫ A.p) hP.symm).trans
        ((Category.assoc V.ambient l A.p).trans
          ((congrArg (V.ambient ≫ ·) hl.w).trans (Category.assoc V.ambient A'.p g).symm))
    have hHom := Spec.map_injective ((cancel_mono aS).mp hSpec)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) r
  have hφ_src : ∀ z : P_R, pA'_to_L (φRing z) = algebraMap K L (pA_to_K z) := by
    intro z
    have hSpec : Spec.map (CommRingCat.ofHom (pA'_to_L.comp φRing)) ≫ hUP.fromSpec =
        Spec.map (CommRingCat.ofHom ((algebraMap K L).comp pA_to_K)) ≫ hUP.fromSpec := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc]
      change Spec.map (CommRingCat.ofHom pA'_to_L) ≫ (Spec.map (CommRingCat.ofHom φRing) ≫ U.ambient) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ (Spec.map (CommRingCat.ofHom pA_to_K) ≫ hUP.fromSpec)
      rw [← hP, ← hAi_sq, ← Category.assoc]
      change (Spec.map (CommRingCat.ofHom pA'_to_L) ≫ hVP.fromSpec) ≫ l =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source ≫ A.i
      rw [← hA'i_sq, ← Category.assoc, ← hW]
      simp only [Category.assoc, hi.w]
      rfl
    have hHom := Spec.map_injective ((cancel_mono hUP.fromSpec).mp hSpec)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom hHom)) z
  haveI : IsScalarTower R K L := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change algebraMap T L (algebraMap R T r) = algebraMap K L (pA_to_K (algebraMap R P_R r))
    rw [← hφ_src (algebraMap R P_R r), hφ_alg r]
    rfl
  let φ : U.extension.Hom V.extension :=
    { toRingHom := φRing
      toRingHom_algebraMap := hφ_alg
      algebraMap_toRingHom := hφ_src }
  refine ⟨R, T, K, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, aS, aS', inferInstance, inferInstance, U, V, φ,
    hS, hP, hW, ?_⟩
  letI : IsOpenImmersion V.source := V.sourceOpen
  rw [hVW.opensRange_fromSpec]
  exact hxVP

/-- Missing input D0 (pinning `e₀`): the affine checks of
`IsNormalizedLCIBaseChange` determine the degree-zero factor comparison,
under the Cartesian squares `hl` and `hi`. On affine presentations compatible
with `g`, `l` and `k` the check identifies the pullback of `e₀` with the
normalized affine comparison; the Cartesian squares let such presentations
cover `A'.W` (without them the check can be vacuous, e.g. for `k` the identity
and `l` translation by one on the affine line), so `e₀` is pinned by the cover
argument of `chartComparisonGluingUnique` applied to this predicate. -/
private lemma e0_eq_of_isNormalizedE0
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l)
    (e₀ e₀' : (Scheme.Modules.pullback k).obj
      ((Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)) ≅
      (Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1))
    (h₀ : IsNormalizedE0 (g := g) (gC := gC) A A' k l e₀) (h₀' : IsNormalizedE0 (g := g) (gC := gC) A A' k l e₀') :
    e₀ = e₀' := by
  apply Iso.ext
  apply hom_ext_of_pullback_eq_on_cover
  intro x
  obtain ⟨R, T, K, L, _, _, _, _, _, _, _, _, _, _, _, aS, aS', _, _, U, V, φ, hS, hP, hW, hx⟩ :=
    exists_compatible_affine_presentations_at A A' k l hl hi x
  refine ⟨Spec (CommRingCat.of L), V.source, V.sourceOpen, hx, ?_⟩
  have h1 := h₀ U V φ hS hP hW
  have h2 := h₀' U V φ hS hP hW
  have heq := h1.trans h2.symm
  letI : IsOpenImmersion V.ambient := V.ambientOpen
  letI : IsClosedImmersion A'.i := A'.regular.1
  let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
    V.overBase V.cartesian
  exact (cancel_mono a'.1.exists.choose.hom).mp heq

/-- Missing input D1 (pinning `e₁`): the affine checks of
`IsNormalizedLCIBaseChange` determine the degree-minus-one factor comparison,
by the same cover argument as D0. -/
private lemma e1_eq_of_isNormalizedE1
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l)
    (e₁ e₁' : (Scheme.Modules.pullback k).obj
        ((@Scheme.Hom.conormal _ _ A.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj) ≅
      (@Scheme.Hom.conormal _ _ A'.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj)
    (h₁ : IsNormalizedE1 (g := g) (gC := gC) A A' k l e₁) (h₁' : IsNormalizedE1 (g := g) (gC := gC) A A' k l e₁') :
    e₁ = e₁' := by
  apply Iso.ext
  apply hom_ext_of_pullback_eq_on_cover
  intro x
  obtain ⟨R, T, K, L, _, _, _, _, _, _, _, _, _, _, _, aS, aS', _, _, U, V, φ, hS, hP, hW, hx⟩ :=
    exists_compatible_affine_presentations_at A A' k l hl hi x
  refine ⟨Spec (CommRingCat.of L), V.source, V.sourceOpen, hx, ?_⟩
  have h1 := h₁ U V φ hS hP hW
  have h2 := h₁' U V φ hS hP hW
  have heq := h1.trans h2.symm
  letI : IsOpenImmersion V.ambient := V.ambientOpen
  letI : IsClosedImmersion A'.i := A'.regular.1
  let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source
    V.overBase V.cartesian
  exact (cancel_mono a'.2.choose_spec.exists.choose.hom).mp heq

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine tests characterize the restrictions of the ambient differential
and ideal maps. The comparison on differentials can be any one respecting d. -/
lemma lci_affine_tests_iff
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l)
    (eAmb : (Scheme.Modules.pullback l).obj (schemeDifferentialPair A.p).1 ≅
      (schemeDifferentialPair A'.p).1)
    (heAmb_pull : ∀ (O : A.P.Opens) (O' : A'.P.Opens) (h : O' ≤ l ⁻¹ᵁ O) (s : Γ(A.P, O)),
      eAmb.hom.app O' (l.pullbackSectionsLE (schemeDifferentialPair A.p).1 O O' h
        ((schemeDifferentialPair A.p).2.d s)) =
      (schemeDifferentialPair A'.p).2.d (l.appLE O O' h s)) :
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion A'.i := A'.regular.1
    let F := Scheme.Modules.pullback k
    ∀ (e₀ : F.obj ((Scheme.Modules.pullback A.i).obj (schemeDifferentialPair A.p).1) ≅
          (Scheme.Modules.pullback A'.i).obj (schemeDifferentialPair A'.p).1)
      (e₁ : F.obj A.i.conormal.obj ≅ A'.i.conormal.obj),
    (∀ {R T K L : Type u} [CommRing R] [CommRing T] [CommRing K] [CommRing L]
      [Algebra R K] [Algebra T L] [Algebra R T] [Algebra K L] [Algebra R L]
      [IsScalarTower R T L] [IsScalarTower R K L]
      {aS : Spec (CommRingCat.of R) ⟶ S} {aS' : Spec (CommRingCat.of T) ⟶ S'}
      [IsOpenImmersion aS] [IsOpenImmersion aS']
      (U : AffineLCIChartPresentation A (B := K) aS)
      (V : AffineLCIChartPresentation A' (B := L) aS')
      (φ : U.extension.Hom V.extension)
      (_ : aS' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ aS)
      (_ : V.ambient ≫ l = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U.ambient)
      (hW : V.source ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source),
      letI : IsOpenImmersion U.ambient := U.ambientOpen
      letI : IsOpenImmersion V.ambient := V.ambientOpen
      letI : IsClosedImmersion A.i := A.regular.1
      letI : IsClosedImmersion A'.i := A'.regular.1
      let a := affineChartCotangentFactors A.p aS U.extension U.ambient U.source U.overBase U.cartesian
      let a' := affineChartCotangentFactors A'.p aS' V.extension V.ambient V.source V.overBase V.cartesian
      let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
      let check {E : A.W.Modules} {E' : A'.W.Modules} {M : ModuleCat.{u} K}
          {M' : ModuleCat.{u} L}
          (t : F.obj E ≅ E')
          (α : (Scheme.Modules.pullback U.source).obj E ≅ tilde M)
          (β : (Scheme.Modules.pullback V.source).obj E' ≅ tilde M')
          (m : L ⊗[K] M →ₗ[L] M') : Prop :=
        ((Scheme.Modules.pullback V.source).mapIso t ≪≫ β).hom =
          ((Scheme.Modules.pullbackComp V.source k).app E ≪≫
            (Scheme.Modules.pullbackCongr hW).app E ≪≫
            ((Scheme.Modules.pullbackComp ρ U.source).app E).symm ≪≫
            (Scheme.Modules.pullback ρ).mapIso α ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap K L))).app M ≪≫
            (tilde.functor (.of L)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) M)).hom ≫
          (tilde.functor (.of L)).map (ModuleCat.ofHom m)
      check e₀ a.1.exists.choose a'.1.exists.choose
        ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) ∧
        check e₁ a.2.choose_spec.exists.choose a'.2.choose_spec.exists.choose
          ((Algebra.Extension.Cotangent.map φ).liftBaseChange L)) ↔
      e₀.hom = (Stacks.AlgebraicGeometry.modulesPullbackSquareIso hi.w).hom.app
        (schemeDifferentialPair A.p).1 ≫ (Scheme.Modules.pullback A'.i).map eAmb.hom ∧
      e₁.hom = (Scheme.Modules.pullback k).map A.i.conormalObjIsoPullbackKer.hom ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso hi.w).hom.app A.i.ker.sheaf ≫
        (Scheme.Modules.pullback A'.i).map
          (A.i.ker.pullbackSheafHom l ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hi.flip).symm)) ≫
        A'.i.conormalObjIsoPullbackKer.inv := by
  intro F e₀ e₁
  obtain ⟨d, hdmap, hdtest⟩ :=
    lci_differential_affine_spec (gC := gC) A A' k l hl hi eAmb heAmb_pull
  obtain ⟨n, hnmap, hntest⟩ :=
    lci_conormal_affine_spec (g := g) (gC := gC) A A' k l hd hi
  rw [← hdmap, ← hnmap]
  constructor
  · intro h
    have h₀ := e0_eq_of_isNormalizedE0 (g := g) (gC := gC) A A' k l hl hi e₀ d
      (fun U V φ hs hp hw => (h U V φ hs hp hw).1) hdtest
    have h₁ := e1_eq_of_isNormalizedE1 (g := g) (gC := gC) A A' k l hl hi e₁ n
      (fun U V φ hs hp hw => (h U V φ hs hp hw).2) hntest
    exact ⟨congrArg Iso.hom h₀, congrArg Iso.hom h₁⟩
  · rintro ⟨h₀, h₁⟩
    rw [Iso.ext h₀, Iso.ext h₁]
    intro R T K L _ _ _ _ _ _ _ _ _ _ _ aS aS' _ _ U V φ hs hp hw
    exact ⟨hdtest U V φ hs hp hw, hntest U V φ hs hp hw⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The normalized base-change comparison of the two local determinant lines
exists and is unique for Cartesian chart squares. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison.0.HodgeAtoms.existsUnique_isNormalizedLCIBaseChange"]
lemma existsUnique_isNormalizedLCIBaseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
    (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l) :
    ∃! θ : (Scheme.Modules.pullback k).obj Line[A] ≅ Line[A'],
      IsNormalizedLCIBaseChange g k l hd θ := by
  obtain ⟨e0, he0⟩ := exists_e0_isNormalized hf hf' hsq A A' k l hd he hl hi
  obtain ⟨e1, he1⟩ := exists_e1_isNormalized hf hf' hsq A A' k l hd he hl hi
  obtain ⟨hq, hn, hn0, hihom, hδ⟩ :=
    isos_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi
  let E0 := (Scheme.Modules.pullback A.i).obj ((schemeDifferentialPair A.p).1)
  let E1 := (@Scheme.Hom.conormal _ _ A.i
    (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj
  let N := (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj E1
  let D := (SheafOfModules.exteriorPower A.W.sheaf A.d).obj E0
  let F := Scheme.Modules.pullback k
  haveI : IsIso ((Scheme.Modules.pullbackExteriorPowerComparison k A.d).app E0) := hn0
  let detE0iso : F.obj D ≅ (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj
      ((Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1)) :=
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison k A.d).app E0) ≪≫
      (SheafOfModules.exteriorPower A'.W.sheaf A.d).mapIso e0 ≪≫
      eqToIso (congrArg
        (fun n => (SheafOfModules.exteriorPower A'.W.sheaf n).obj
          ((Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1))) hd)
  let detE0 : F.obj D ⟶ (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj
      ((Scheme.Modules.pullback A'.i).obj ((schemeDifferentialPair A'.p).1)) :=
    detE0iso.hom
  haveI : IsIso detE0 := detE0iso.isIso_hom
  let detE1 : F.obj N ≅ (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj
      ((@Scheme.Hom.conormal _ _ A'.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj) :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app E1) hn ≪≫
      (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).mapIso e1 ≪≫
      eqToIso (congrArg
        (fun n => (SheafOfModules.exteriorPower A'.W.sheaf (n - 1)).obj
          ((@Scheme.Hom.conormal _ _ A'.i
            (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj)) hd)
  letI : Closed N := MonoidalClosed.closed (C := A.W.Modules) N
  letI : Closed (F.obj N) := MonoidalClosed.closed (C := A'.W.Modules) (F.obj N)
  let dualIso : F.obj ((ihom N).obj (𝟙_ A.W.Modules)) ≅
      (ihom ((SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj
        ((@Scheme.Hom.conormal _ _ A'.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj))).obj
        (𝟙_ A'.W.Modules) :=
    @asIso _ _ _ _ ((@CategoryTheory.Functor.ihomComparison _ _ _ _ _ _
        (Scheme.Modules.pullback k) _ N
        (MonoidalClosed.closed (C := A.W.Modules) N)
        (MonoidalClosed.closed (C := A'.W.Modules)
          ((Scheme.Modules.pullback k).obj N))).app (𝟙_ A.W.Modules)) hihom ≪≫
      (ihom (F.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso k) ≪≫
      (MonoidalClosed.internalHom.mapIso detE1.symm.op).app (𝟙_ A'.W.Modules)
  let dual : F.obj ((ihom N).obj (𝟙_ A.W.Modules)) ⟶
      (ihom ((SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj
        ((@Scheme.Hom.conormal _ _ A'.i
          (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj))).obj
        (𝟙_ A'.W.Modules) :=
    dualIso.hom
  haveI : IsIso dual := dualIso.isIso_hom
  let θ : F.obj Line[A] ≅ Line[A'] :=
    (F.mapIso (eqToIso
      (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
        A.conormalRank).symm)).symm ≪≫
    (@asIso _ _ _ _ (Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules))) hδ ≪≫
      MonoidalCategory.tensorIso detE0iso dualIso) ≪≫
    (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
      A'.conormalRank)).symm
  have e1eq : F.map (eqToHom
      (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
        A.conormalRank).symm) =
    (F.mapIso (eqToIso
      (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
        A.conormalRank).symm)).hom :=
    (congrArg F.map (eqToIso.hom _)).symm.trans (Functor.mapIso_hom F _).symm
  have hdet : F.map (eqToHom
        (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
          A.conormalRank).symm) ≫ θ.hom ≫
      eqToHom (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
        A'.conormalRank) =
      Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules)) ≫ (detE0 ⊗ₘ dual) := by
    rw [e1eq]
    rw [show θ.hom = (F.mapIso (eqToIso
        (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
          A.conormalRank).symm)).inv ≫
      (Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules)) ≫
        (detE0iso.hom ⊗ₘ dualIso.hom)) ≫
      eqToHom (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
        A'.conormalRank).symm from rfl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    exact (congrArg (fun f => (Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules)) ≫
      (detE0iso.hom ⊗ₘ dualIso.hom)) ≫ f)
      (eqToHom_refl _ ((localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
        A'.regular A'.conormalRank).symm.trans
        (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
          A'.conormalRank)))).trans (Category.comp_id _)
  refine ⟨θ, ?_, ?_⟩
  · show IsNormalizedLCIBaseChange g k l hd θ
    rw [isNormalizedLCIBaseChange_iff]
    refine ⟨e0, e1, hn, hq, hdet, ?_⟩
    intro R T K L _ _ _ _ _ _ _ _ _ _ _ aS aS' _ _ U V φ h1 h2 hW
    exact ⟨he0 U V φ h1 h2 hW, he1 U V φ h1 h2 hW⟩
  · intro θ' hθ'
    rw [isNormalizedLCIBaseChange_iff] at hθ'
    obtain ⟨e0', e1', hn', hq', hdet', haff'⟩ := hθ'
    have he0eq : e0 = e0' :=
      e0_eq_of_isNormalizedE0 (g := g) (gC := gC) A A' k l hl hi e0 e0' he0
        (fun U V φ h1 h2 hW => (haff' U V φ h1 h2 hW).1)
    have he1eq : e1 = e1' :=
      e1_eq_of_isNormalizedE1 (g := g) (gC := gC) A A' k l hl hi e1 e1' he1
        (fun U V φ h1 h2 hW => (haff' U V φ h1 h2 hW).2)
    rw [← he0eq, ← he1eq] at hdet'
    have key : (F.mapIso (eqToIso
        (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
          A.conormalRank).symm)).hom ≫ θ'.hom ≫
        (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
          A'.regular A'.conormalRank)).hom =
        (F.mapIso (eqToIso
          (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
            A.conormalRank).symm)).hom ≫ θ.hom ≫
          (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
            A'.regular A'.conormalRank)).hom :=
      hdet'.trans hdet.symm
    apply Iso.ext
    calc θ'.hom = (F.mapIso (eqToIso
          (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
            A.conormalRank).symm)).inv ≫
          ((F.mapIso (eqToIso
            (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
              A.conormalRank).symm)).hom ≫ θ'.hom ≫
            (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
              A'.regular A'.conormalRank)).hom) ≫
          (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
            A'.regular A'.conormalRank)).inv := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
      _ = (F.mapIso (eqToIso
          (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
            A.conormalRank).symm)).inv ≫
          ((F.mapIso (eqToIso
            (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
              A.conormalRank).symm)).hom ≫ θ.hom ≫
            (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
              A'.regular A'.conormalRank)).hom) ≫
          (eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive
            A'.regular A'.conormalRank)).inv := by rw [key]
      _ = θ.hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- Missing descent hom-ext input: an isomorphism from `gC^* ω_f` to `ω_{f'}` is
determined by its chart comparisons on every pair of charts related by Cartesian
squares. Base-changed charts cover `C'`, the chart isomorphisms conjugate those
comparisons to pullbacks of the isomorphism along the chart maps, and morphisms
of the glued module are determined by a jointly surjective étale cover. -/
private lemma dualizingLine_eq_of_chartComparison_eq
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (b b' : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (h : ∀ (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
      (l : A'.P ⟶ A.P) (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC),
      IsPullback l A'.p A.p g → IsPullback k A'.i A.i l →
        schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w =
          schemeNodalDualizingLine_chartComparison hf hf' b' A A' k he.w) :
    b = b' := by
  classical
  letI := hf
  letI := hf'
  -- Base-change every chart of `f` along the Cartesian square.
  have bc : ∀ A : LCICurveChart f, ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
      (l : A'.P ⟶ A.P), A.d = A'.d ∧ IsPullback k A'.e A.e gC ∧
        IsPullback l A'.p A.p g ∧ IsPullback k A'.i A.i l :=
    fun A => lciCurveChart_exists_baseChange hsq A
  choose A' k l hd he hl hi using bc
  -- The base-changed chart maps form a jointly surjective étale family on `C'`.
  have hCover : Sieve.ofArrows (fun A => (A' A).W) (fun A => (A' A).e) ∈
      Scheme.etaleTopology C' := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun A => (A' A).etale⟩
    intro x
    obtain ⟨A, gm, hgm, y, hy⟩ := nodalChart_refinement_cover f (𝟙 C) (gC x)
    have hx : gC x ∈ Set.range A.e := by
      rw [← hgm]
      exact ⟨y, hy⟩
    refine ⟨A, ?_⟩
    rw [Scheme.Pullback.range_snd_of_isPullback (he A)]
    exact hx
  -- View `b`, `b'` as morphisms in the invertible-sheaf pseudofunctor over `C'`.
  let ω := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
  let ω' := @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf'
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C ω :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C' ω' :=
    schemeNodalDualizingLine_isInvertible (𝟙 S') f' f' (Category.comp_id f')
  let M₁ : invertibleSheafPseudofunctor.obj (.mk (op C')) :=
    ⟨(Scheme.Modules.pullback gC).obj ω, inferInstance⟩
  let M₂ : invertibleSheafPseudofunctor.obj (.mk (op C')) :=
    ⟨ω', inferInstance⟩
  let φ : M₁ ⟶ M₂ := ObjectProperty.homMk b.hom
  let φ' : M₁ ⟶ M₂ := ObjectProperty.homMk b'.hom
  have hPre : invertibleSheafPseudofunctor.IsPrestackFor
      (Presieve.ofArrows (fun A => (A' A).W) (fun A => (A' A).e)) :=
    etale_invertible_sheaf_isPrestackFor (fun A => (A' A).e) hCover
  have hφ : φ = φ' := by
    apply Pseudofunctor.IsPrestackFor.hom_ext hPre
    intro T r hr
    obtain ⟨A⟩ := hr
    -- The chart-comparison equality for this base-changed pair, unwound.
    have hcc := h A (A' A) (k A) (l A) (hd A) (he A) (hl A) (hi A)
    rw [schemeNodalDualizingLine_chartComparison_def,
      schemeNodalDualizingLine_chartComparison_def] at hcc
    dsimp only at hcc
    have key : (Scheme.Modules.pullback (A' A).e).map b.hom =
        (Scheme.Modules.pullback (A' A).e).map b'.hom := by
      have hh := congrArg Iso.hom hcc
      simp only [Iso.trans_hom, Functor.mapIso_hom] at hh
      apply (cancel_mono
        (@schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
          (Category.comp_id f') hf' (A' A)).hom).1
      apply (cancel_epi
        (((Scheme.Modules.pullback (k A)).mapIso
            (@schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f
              (Category.comp_id f) hf A).symm) ≪≫
          (Scheme.Modules.pullbackComp (k A) A.e).app ω ≪≫
          (Scheme.Modules.pullbackCongr (he A).w).app ω ≪≫
          ((Scheme.Modules.pullbackComp (A' A).e gC).app ω).symm).hom).1
      simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, ω] using hh
    -- Transport `key` through the full-subcategory pullback functor.
    have key' : ((invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.map φ).hom =
        ((invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.map φ').hom :=
      key
    have := congrArg ObjectProperty.homMk key'
    exact this
  have hhom : b.hom = b'.hom :=
    congrArg (fun ψ : M₁ ⟶ M₂ => ψ.hom) hφ
  exact Iso.ext hhom

/-- Uniqueness of a normalized comparison: normalization pins every chart
comparison by `existsUnique_isNormalizedLCIBaseChange`, and the resulting chart
equalities pin the isomorphism by `dualizingLine_eq_of_chartComparison_eq`. -/
private lemma schemeNodalDualizingLine_normalizedComparison_unique
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (b b' : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (hb : IsNormalizedDualizingLineComparison g gC hsq hf hf' b)
    (hb' : IsNormalizedDualizingLineComparison g gC hsq hf hf' b') :
    b = b' := by
  apply dualizingLine_eq_of_chartComparison_eq hf hf' hsq
  intro A A' k l hd he hl hi
  have h1 : IsNormalizedLCIBaseChange g k l hd
      (schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w) :=
    (isNormalizedDualizingLineComparison_iff g gC hsq hf hf' b).mp hb A A' k l hd he hl hi
  have h2 : IsNormalizedLCIBaseChange g k l hd
      (schemeNodalDualizingLine_chartComparison hf hf' b' A A' k he.w) :=
    (isNormalizedDualizingLineComparison_iff g gC hsq hf hf' b').mp hb' A A' k l hd he hl hi
  exact (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).unique h1 h2

/-- The local isomorphism over a chart space `A'.W` corresponding to a chart
comparison `θ`: the pullback of a putative global comparison to `A'.W`,
conjugated by the chart isomorphisms and pullback comparisons. -/
private noncomputable def chartLocalIso
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f')
    (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
    (hk : k ≫ A.e = A'.e ≫ gC)
    (θ : (Scheme.Modules.pullback k).obj Line[A] ≅ Line[A']) :
    (Scheme.Modules.pullback A'.e).obj
        ((Scheme.Modules.pullback gC).obj
          (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf)) ≅
      (Scheme.Modules.pullback A'.e).obj
        (@schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf') :=
  (Scheme.Modules.pullbackComp A'.e gC).app _ ≪≫
    (Scheme.Modules.pullbackCongr hk.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp k A.e).app _).symm ≪≫
    (Scheme.Modules.pullback k).mapIso
      (@schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A) ≪≫
    θ ≪≫
    (@schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
      (Category.comp_id f') hf' A').symm

/-- The pullback of the dualizing line of `f` to `C'`, as an object of the
invertible-sheaf pseudofunctor. -/
private noncomputable def dualizingPullbackObj
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) :
    invertibleSheafPseudofunctor.obj (.mk (op C')) :=
  ⟨(Scheme.Modules.pullback gC).obj
      (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf), by
    haveI := hf
    haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) :=
      schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
    infer_instance⟩

/-- The dualizing line of `f'`, as an object of the invertible-sheaf
pseudofunctor. -/
private noncomputable def dualizingObj
    {S' C' : Scheme.{u}} {f' : C' ⟶ S'} (hf' : PrestableFamily f') :
    invertibleSheafPseudofunctor.obj (.mk (op C')) :=
  ⟨@schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf', by
    haveI := hf'
    exact schemeNodalDualizingLine_isInvertible (𝟙 S') f' f' (Category.comp_id f')⟩

/-- Missing compatibility input for gluing: the local morphisms defined by the
chosen normalized chart comparisons for two base-changed chart pairs agree
after pullback to any common scheme over the two chart spaces. Both sides,
conjugated by the chart isomorphisms and pullback comparisons, are normalized
comparisons on a common refinement, hence equal by
`existsUnique_isNormalizedLCIBaseChange`; the conjugations are the transition
compatibilities of `schemeNodalDualizingLine_chartComparison_transition`. -/
private lemma chartLocalIso_pullHom_common
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (A D : LCICurveChart f) (A' D' : LCICurveChart f')
    (kA : A'.W ⟶ A.W) (lA : A'.P ⟶ A.P) (hdA : A.d = A'.d)
    (heA : IsPullback kA A'.e A.e gC) (hlA : IsPullback lA A'.p A.p g)
    (hiA : IsPullback kA A'.i A.i lA)
    (kD : D'.W ⟶ D.W) (lD : D'.P ⟶ D.P) (hdD : D.d = D'.d)
    (heD : IsPullback kD D'.e D.e gC) (hlD : IsPullback lD D'.p D.p g)
    (hiD : IsPullback kD D'.i D.i lD)
    (sA : (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj
        (dualizingPullbackObj (S' := S') (C' := C') hf) ⟶
      (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj
        (dualizingObj hf'))
    (hsA : sA.hom = (chartLocalIso hf hf' A A' kA heA.w
      (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' kA lA hdA heA hlA hiA).exists.choose).hom)
    (sD : (invertibleSheafPseudofunctor.map D'.e.op.toLoc).toFunctor.obj
        (dualizingPullbackObj (S' := S') (C' := C') hf) ⟶
      (invertibleSheafPseudofunctor.map D'.e.op.toLoc).toFunctor.obj
        (dualizingObj hf'))
    (hsD : sD.hom = (chartLocalIso hf hf' D D' kD heD.w
      (existsUnique_isNormalizedLCIBaseChange hf hf' hsq D D' kD lD hdD heD hlD hiD).exists.choose).hom)
    {Z : Scheme.{u}} (hA : Z ⟶ A'.W) (hD : Z ⟶ D'.W) (hZ : hA ≫ A'.e = hD ≫ D'.e) :
    pullHom sA hA (hA ≫ A'.e) (hA ≫ A'.e) rfl rfl =
      pullHom sD hD (hA ≫ A'.e) (hA ≫ A'.e) hZ.symm hZ.symm := by
  classical
  letI := hf
  letI := hf'
  let M₁ := dualizingPullbackObj (S' := S') (C' := C') (gC := gC) hf
  let M₂ := dualizingObj hf'
  -- Step 1: Unfold `.hom` of `pullHom` in `invertibleSheafPseudofunctor`.
  have hpullHom_hom :
      ∀ {X₁ X₂ W₁ W₂ : Scheme.{u}}
        {N₁ : invertibleSheafPseudofunctor.obj (.mk (op X₁))}
        {N₂ : invertibleSheafPseudofunctor.obj (.mk (op X₂))}
        {f₁ : W₁ ⟶ X₁} {f₂ : W₁ ⟶ X₂}
        (ψ : (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj N₁ ⟶
          (invertibleSheafPseudofunctor.map f₂.op.toLoc).toFunctor.obj N₂)
        (c : W₂ ⟶ W₁) (gf₁ : W₂ ⟶ X₁) (gf₂ : W₂ ⟶ X₂)
        (h₁ : c ≫ f₁ = gf₁) (h₂ : c ≫ f₂ = gf₂),
        (pullHom ψ c gf₁ gf₂ h₁ h₂).hom =
          ((Scheme.Modules.pullbackComp c f₁).app N₁.obj ≪≫
            (Scheme.Modules.pullbackCongr h₁).app N₁.obj).inv ≫
          (Scheme.Modules.pullback c).map ψ.hom ≫
          ((Scheme.Modules.pullbackComp c f₂).app N₂.obj ≪≫
            (Scheme.Modules.pullbackCongr h₂).app N₂.obj).hom := by
    intro X₁ X₂ W₁ W₂ N₁ N₂ f₁ f₂ ψ c gf₁ gf₂ h₁ h₂
    subst h₁ h₂
    dsimp [pullHom, Pseudofunctor.mapComp', invertibleSheafPseudofunctor]
    simp only [Category.id_comp, Category.comp_id, Scheme.Modules.pullbackCongr,
      eqToIso_refl, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv,
      Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
    rfl
  -- Step 2: Pulling a `chartLocalIso` along a base-changed étale refinement gives the target `chartLocalIso`.
  have pullHom_chartLocalIso_eq :
      ∀ (B E : LCICurveChart f) (B' E' : LCICurveChart f')
        (kB : B'.W ⟶ B.W) (lB : B'.P ⟶ B.P) (hdB : B.d = B'.d)
        (heB : IsPullback kB B'.e B.e gC) (hlB : IsPullback lB B'.p B.p g)
        (hiB : IsPullback kB B'.i B.i lB)
        (kE : E'.W ⟶ E.W) (lE : E'.P ⟶ E.P) (hdE : E.d = E'.d)
        (heE : IsPullback kE E'.e E.e gC) (hlE : IsPullback lE E'.p E.p g)
        (hiE : IsPullback kE E'.i E.i lE)
        (r : E.W ⟶ B.W) (r' : E'.W ⟶ B'.W) [Etale r] [Etale r']
        (hr : r ≫ B.e = E.e) (hr' : r' ≫ B'.e = E'.e) (hk : r' ≫ kB = kE ≫ r)
        (sB : (invertibleSheafPseudofunctor.map B'.e.op.toLoc).toFunctor.obj M₁ ⟶
          (invertibleSheafPseudofunctor.map B'.e.op.toLoc).toFunctor.obj M₂)
        (_ : sB.hom = (chartLocalIso hf hf' B B' kB heB.w
          (existsUnique_isNormalizedLCIBaseChange hf hf' hsq B B' kB lB hdB heB hlB hiB).exists.choose).hom)
        (sE : (invertibleSheafPseudofunctor.map E'.e.op.toLoc).toFunctor.obj M₁ ⟶
          (invertibleSheafPseudofunctor.map E'.e.op.toLoc).toFunctor.obj M₂)
        (_ : sE.hom = (chartLocalIso hf hf' E E' kE heE.w
          (existsUnique_isNormalizedLCIBaseChange hf hf' hsq E E' kE lE hdE heE hlE hiE).exists.choose).hom),
        pullHom sB r' E'.e E'.e hr' hr' = sE := by
    intro B E B' E' kB lB hdB heB hlB hiB kE lE hdE heE hlE hiE r r' _ _ hr hr' hk sB hsB sE hsE
    have hhom : (pullHom sB r' E'.e E'.e hr' hr').hom = sE.hom := by
      rw [hpullHom_hom sB r' E'.e E'.e hr' hr', hsB, hsE]
      let L := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
      let L' := @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf'
      let αB := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf B
      let αE := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf E
      let αB' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf' B'
      let αE' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf' E'
      let θB := (existsUnique_isNormalizedLCIBaseChange hf hf' hsq B B' kB lB hdB heB hlB hiB).exists.choose
      let θE := (existsUnique_isNormalizedLCIBaseChange hf hf' hsq E E' kE lE hdE heE hlE hiE).exists.choose
      let τ := (local_orientation_comparison_exists f B E r hr).exists.choose
      let τ' := (local_orientation_comparison_exists f' B' E' r' hr').exists.choose
      have hNatB : (Scheme.Modules.pullback r).mapIso αB ≪≫ τ =
          (Scheme.Modules.pullbackComp r B.e).app L ≪≫
            (Scheme.Modules.pullbackCongr hr).app L ≪≫ αE :=
        @schemeNodalDualizingLine_chartIso_natural S S C (𝟙 S) f f (Category.comp_id f) hf B E r ‹Etale r› hr
      have hNatB' : (Scheme.Modules.pullback r').mapIso αB' ≪≫ τ' =
          (Scheme.Modules.pullbackComp r' B'.e).app L' ≪≫
            (Scheme.Modules.pullbackCongr hr').app L' ≪≫ αE' :=
        @schemeNodalDualizingLine_chartIso_natural S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf' B' E' r' ‹Etale r'› hr'
      have hRight : (Scheme.Modules.pullback r').map αB'.inv ≫
          (Scheme.Modules.pullbackComp r' B'.e).hom.app L' ≫
          (Scheme.Modules.pullbackCongr hr').hom.app L' =
          τ'.hom ≫ αE'.inv := by
        have h1 := congrArg Iso.hom hNatB'
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h1
        apply (cancel_epi ((Scheme.Modules.pullback r').map αB'.hom)).1
        apply (cancel_mono αE'.hom).1
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp]
        exact h1.symm
      have hTrans : (Scheme.Modules.pullback r').map θB.hom ≫ τ'.hom =
          (Scheme.Modules.pullbackComp r' kB).hom.app Line[B] ≫
            (Scheme.Modules.pullbackCongr hk).hom.app Line[B] ≫
            (Scheme.Modules.pullbackComp kE r).inv.app Line[B] ≫
            (Scheme.Modules.pullback kE).map τ.hom ≫ θE.hom := by
        have h := normalizedLCIBaseChange_transition hsq B E B' E'
          kB lB hdB heB hlB hiB kE lE hdE heE hlE hiE r r' hr hr' hk
          θB (existsUnique_isNormalizedLCIBaseChange hf hf' hsq B B' kB lB hdB heB hlB hiB).exists.choose_spec
          θE (existsUnique_isNormalizedLCIBaseChange hf hf' hsq E E' kE lE hdE heE hlE hiE).exists.choose_spec
          τ (local_orientation_comparison_exists f B E r hr).exists.choose_spec
          τ' (local_orientation_comparison_exists f' B' E' r' hr').exists.choose_spec
        simpa only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
          Functor.mapIso_hom, Category.assoc] using congrArg Iso.hom h
      change ((Scheme.Modules.pullbackComp r' B'.e).app ((Scheme.Modules.pullback gC).obj L) ≪≫
          (Scheme.Modules.pullbackCongr hr').app ((Scheme.Modules.pullback gC).obj L)).inv ≫
        (Scheme.Modules.pullback r').map (chartLocalIso hf hf' B B' kB heB.w θB).hom ≫
        ((Scheme.Modules.pullbackComp r' B'.e).app L' ≪≫
          (Scheme.Modules.pullbackCongr hr').app L').hom =
        (chartLocalIso hf hf' E E' kE heE.w θE).hom
      dsimp only [chartLocalIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Functor.mapIso_hom]
      simp only [Functor.map_comp, Category.assoc]
      change ((Scheme.Modules.pullbackComp r' B'.e).app ((Scheme.Modules.pullback gC).obj L) ≪≫
          (Scheme.Modules.pullbackCongr hr').app ((Scheme.Modules.pullback gC).obj L)).inv ≫
        (Scheme.Modules.pullback r').map ((Scheme.Modules.pullbackComp B'.e gC).hom.app L) ≫
        (Scheme.Modules.pullback r').map ((Scheme.Modules.pullbackCongr heB.w.symm).hom.app L) ≫
        (Scheme.Modules.pullback r').map ((Scheme.Modules.pullbackComp kB B.e).inv.app L) ≫
        (Scheme.Modules.pullback r').map ((Scheme.Modules.pullback kB).map αB.hom) ≫
        (Scheme.Modules.pullback r').map θB.hom ≫
        (Scheme.Modules.pullback r').map αB'.inv ≫
        (Scheme.Modules.pullbackComp r' B'.e).hom.app L' ≫
        (Scheme.Modules.pullbackCongr hr').hom.app L' =
        (Scheme.Modules.pullbackComp E'.e gC).hom.app L ≫
        (Scheme.Modules.pullbackCongr heE.w.symm).hom.app L ≫
        (Scheme.Modules.pullbackComp kE E.e).inv.app L ≫
        (Scheme.Modules.pullback kE).map αE.hom ≫
        θE.hom ≫ αE'.inv
      rw [hRight, reassoc_of% hTrans]
      have n₁ {X₀ : E'.W.Modules} (m : _ ⟶ X₀) :=
        (Scheme.Modules.pullbackComp r' kB).hom.naturality_assoc αB.hom m
      have n₂ {X₀ : E'.W.Modules} (m : _ ⟶ X₀) :=
        (Scheme.Modules.pullbackCongr hk).hom.naturality_assoc αB.hom m
      have n₃ {X₀ : E'.W.Modules} (m : _ ⟶ X₀) :=
        (Scheme.Modules.pullbackComp kE r).inv.naturality_assoc αB.hom m
      simp only [Functor.comp_map] at n₁ n₃
      rw [n₁, n₂, n₃]
      have hLeft : (Scheme.Modules.pullback kE).map ((Scheme.Modules.pullback r).map αB.hom) ≫
          (Scheme.Modules.pullback kE).map τ.hom =
          (Scheme.Modules.pullback kE).map ((Scheme.Modules.pullbackComp r B.e).hom.app L) ≫
            (Scheme.Modules.pullback kE).map ((Scheme.Modules.pullbackCongr hr).hom.app L) ≫
            (Scheme.Modules.pullback kE).map αE.hom := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        congr 1
        simpa only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc] using
          congrArg Iso.hom hNatB
      rw [reassoc_of% hLeft]
      -- Cancel `(pullback kE).map αE.hom ≫ θE.hom ≫ αE'.inv` on the right.
      simp only [← Category.assoc]
      apply congrArg (· ≫ αE'.inv)
      apply congrArg (· ≫ θE.hom)
      apply congrArg (· ≫ (Scheme.Modules.pullback kE).map αE.hom)
      simp only [Category.assoc]
      -- Cancel `((pullbackComp r' B'.e) ≪≫ (pullbackCongr hr')).inv` on the left and
      -- `(pullbackComp kE E.e).hom.app L` on the right.
      apply (cancel_epi (((Scheme.Modules.pullbackComp r' B'.e).app ((Scheme.Modules.pullback gC).obj L) ≪≫
        (Scheme.Modules.pullbackCongr hr').app ((Scheme.Modules.pullback gC).obj L)).hom)).1
      apply (cancel_mono ((Scheme.Modules.pullbackComp kE E.e).hom.app L)).1
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_app, Category.comp_id]
      have collapseRight :
          (Scheme.Modules.pullbackComp kE r).inv.app ((Scheme.Modules.pullback B.e).obj L) ≫
              (Scheme.Modules.pullback kE).map ((Scheme.Modules.pullbackComp r B.e).hom.app L) ≫
              (Scheme.Modules.pullback kE).map ((Scheme.Modules.pullbackCongr hr).hom.app L) ≫
              (Scheme.Modules.pullbackComp kE E.e).hom.app L =
            (Scheme.Modules.pullbackComp (kE ≫ r) B.e).hom.app L ≫
              eqToHom (by simp only [Category.assoc, hr]) := by
        rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
          Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
          Iso.inv_hom_id_app, Category.comp_id, eqToHom_trans]
      have collapseLeft :
          (Scheme.Modules.pullback r').map ((Scheme.Modules.pullbackComp kB B.e).inv.app L) ≫
              (Scheme.Modules.pullbackComp r' kB).hom.app ((Scheme.Modules.pullback B.e).obj L) ≫
              (Scheme.Modules.pullbackComp (r' ≫ kB) B.e).hom.app L =
            (Scheme.Modules.pullbackComp r' (kB ≫ B.e)).hom.app L ≫
              eqToHom (by simp only [Category.assoc]) := by
        apply (cancel_epi ((Scheme.Modules.pullbackComp r' (kB ≫ B.e)).inv.app L)).1
        simp only [Scheme.Modules.pseudofunctor_associativity_app,
          Iso.inv_hom_id_app_assoc]
      have congrSecond {X₀ Y₀ Z₀ : Scheme.{u}} (a : X₀ ⟶ Y₀) {v w : Y₀ ⟶ Z₀} (hv : v = w)
          (M : Z₀.Modules) {N : X₀.Modules} (m : (Scheme.Modules.pullback (a ≫ w)).obj M ⟶ N) :
          (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr hv).hom.app M) ≫
              (Scheme.Modules.pullbackComp a w).hom.app M ≫ m =
            (Scheme.Modules.pullbackComp a v).hom.app M ≫ eqToHom (by rw [hv]) ≫ m := by
        subst hv
        simp [Scheme.Modules.pullbackCongr]
      rw [collapseRight,
        Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hk,
        reassoc_of% collapseLeft,
        congrSecond r' heB.w.symm L,
        Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
      dsimp only [Iso.trans_hom, Iso.app_hom]
      simp only [Category.assoc]
      congr 1
      rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hr' gC]
      simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
    exact congrArg ObjectProperty.homMk hhom
  -- Step 3: Reduce to the universal fiber product `Y' = pullback A'.e D'.e`.
  let Y' : Scheme.{u} := pullback A'.e D'.e
  let pA' : Y' ⟶ A'.W := pullback.fst A'.e D'.e
  let pD' : Y' ⟶ D'.W := pullback.snd A'.e D'.e
  have hY' : pullHom sA pA' (pA' ≫ A'.e) (pA' ≫ A'.e) rfl rfl =
      pullHom sD pD' (pA' ≫ A'.e) (pA' ≫ A'.e) pullback.condition.symm pullback.condition.symm := by
    let Y : Scheme.{u} := pullback A.e D.e
    let pA : Y ⟶ A.W := pullback.fst A.e D.e
    let pD : Y ⟶ D.W := pullback.snd A.e D.e
    let kY : Y' ⟶ Y := pullback.lift (pA' ≫ kA) (pD' ≫ kD) (by
      dsimp only [pA', pD']
      rw [Category.assoc, heA.w, Category.assoc, heD.w, pullback.condition_assoc])
    have hkY_w : kY ≫ (pA ≫ A.e) = (pA' ≫ A'.e) ≫ gC := by
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, heA.w, Category.assoc]
    have hkY_pb : IsPullback kY (pA' ≫ A'.e) (pA ≫ A.e) gC := by
      refine IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk kY (pA' ≫ A'.e) hkY_w) fun s => ?_)
      have hA_eq : (s.fst ≫ pA) ≫ A.e = s.snd ≫ gC := by
        rw [Category.assoc]; exact s.condition
      have hD_eq : (s.fst ≫ pD) ≫ D.e = s.snd ≫ gC := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, hA_eq]
      let lA' : s.pt ⟶ A'.W := heA.lift (s.fst ≫ pA) s.snd hA_eq
      let lD' : s.pt ⟶ D'.W := heD.lift (s.fst ≫ pD) s.snd hD_eq
      have hlAD : lA' ≫ A'.e = lD' ≫ D'.e := by
        rw [heA.lift_snd, heD.lift_snd]
      refine ⟨pullback.lift lA' lD' hlAD, ?_, ?_, ?_⟩
      · dsimp only [PullbackCone.mk_fst]
        apply pullback.hom_ext
        · dsimp only [kY]
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, heA.lift_fst]
        · dsimp only [kY]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, heD.lift_fst]
      · dsimp only [PullbackCone.mk_snd, pA']
        rw [← Category.assoc, pullback.lift_fst, heA.lift_snd]
      · intro m hm1 hm2
        dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2 ⊢
        refine @pullback.hom_ext _ _ _ _ _ A'.e D'.e _ _ m (pullback.lift lA' lD' hlAD) ?_ ?_
        · apply heA.hom_ext
          · rw [Category.assoc, pullback.lift_fst, heA.lift_fst]
            have h := congrArg (· ≫ pA) hm1
            simpa only [kY, pA', pA, Category.assoc, pullback.lift_fst] using h
          · rw [Category.assoc, pullback.lift_fst, heA.lift_snd]
            exact hm2
        · apply heD.hom_ext
          · rw [Category.assoc, pullback.lift_snd, heD.lift_fst]
            have h := congrArg (· ≫ pD) hm1
            simpa only [kY, pD', pD, Category.assoc, pullback.lift_snd] using h
          · rw [Category.assoc, pullback.lift_snd, heD.lift_snd, ← pullback.condition]
            exact hm2
    haveI : Etale pA := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A.e D.e).flip D.etale
    haveI : Etale A.e := A.etale
    haveI : Etale (pA ≫ A.e) := inferInstance
    haveI : Etale pA' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A'.e D'.e).flip D'.etale
    haveI : Etale A'.e := A'.etale
    haveI : Etale (pA' ≫ A'.e) := inferInstance
    have hcovY : ∀ y : Y, ∃ (E : LCICurveChart f) (gm : E.W ⟶ Y),
        gm ≫ (pA ≫ A.e) = E.e ∧ y ∈ Set.range gm := fun y =>
      nodalChart_refinement_cover f (pA ≫ A.e) y
    choose E gm hgm hy using hcovY
    have hbcE : ∀ y : Y, ∃ (E' : LCICurveChart f') (kE : E'.W ⟶ (E y).W) (lE : E'.P ⟶ (E y).P),
        (E y).d = E'.d ∧ IsPullback kE E'.e (E y).e gC ∧ IsPullback lE E'.p (E y).p g ∧
          IsPullback kE E'.i (E y).i lE := fun y =>
      lciCurveChart_exists_baseChange hsq (E y)
    choose E' kE lE hdE heE hlE hiE using hbcE
    let gm' : ∀ y : Y, (E' y).W ⟶ Y' := fun y =>
      hkY_pb.lift (kE y ≫ gm y) (E' y).e (by rw [Category.assoc, hgm y, (heE y).w])
    have hgm'_pb : ∀ y : Y, IsPullback (kE y) (gm' y) (gm y) kY := fun y =>
      (IsPullback.paste_vert_iff hkY_pb (hkY_pb.lift_fst _ _ _).symm).mp
        (by simpa only [hkY_pb.lift_snd, hgm y] using heE y)
    have hCoverY' : Sieve.ofArrows (fun y => (E' y).W) gm' ∈ Scheme.etaleTopology Y' := by
      apply Precoverage.generate_mem_toGrothendieck
      apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
      refine ⟨?_, fun y => ?_⟩
      · intro y'
        refine ⟨kY y', ?_⟩
        rw [Scheme.Pullback.range_snd_of_isPullback (hgm'_pb (kY y'))]
        exact hy (kY y')
      · haveI : Etale (gm' y ≫ (pA' ≫ A'.e)) := by
          rw [hkY_pb.lift_snd]; exact (E' y).etale
        exact Stacks.AlgebraicGeometry.Etale.of_comp_right (gm' y) (pA' ≫ A'.e)
    have hPreY' : invertibleSheafPseudofunctor.IsPrestackFor
        (Presieve.ofArrows (fun y => (E' y).W) gm') :=
      etale_invertible_sheaf_isPrestackFor gm' hCoverY'
    apply Pseudofunctor.IsPrestackFor.hom_ext hPreY'
    intro T r hr
    obtain ⟨y⟩ := hr
    have hL_pull : pullHom (pullHom sA pA' (pA' ≫ A'.e) (pA' ≫ A'.e) rfl rfl) (gm' y)
        (E' y).e (E' y).e (hkY_pb.lift_snd _ _ _) (hkY_pb.lift_snd _ _ _) =
        pullHom sA (gm' y ≫ pA') (E' y).e (E' y).e
          (by rw [Category.assoc]; exact hkY_pb.lift_snd _ _ _)
          (by rw [Category.assoc]; exact hkY_pb.lift_snd _ _ _) := by
      rw [pullHom_pullHom]
    have hR_pull : pullHom (pullHom sD pD' (pA' ≫ A'.e) (pA' ≫ A'.e)
          pullback.condition.symm pullback.condition.symm) (gm' y)
        (E' y).e (E' y).e (hkY_pb.lift_snd _ _ _) (hkY_pb.lift_snd _ _ _) =
        pullHom sD (gm' y ≫ pD') (E' y).e (E' y).e
          (by rw [Category.assoc, ← pullback.condition]; exact hkY_pb.lift_snd _ _ _)
          (by rw [Category.assoc, ← pullback.condition]; exact hkY_pb.lift_snd _ _ _) := by
      rw [pullHom_pullHom]
    let θE := (existsUnique_isNormalizedLCIBaseChange hf hf' hsq (E y) (E' y) (kE y) (lE y)
      (hdE y) (heE y) (hlE y) (hiE y)).exists.choose
    let sE : (invertibleSheafPseudofunctor.map (E' y).e.op.toLoc).toFunctor.obj M₁ ⟶
        (invertibleSheafPseudofunctor.map (E' y).e.op.toLoc).toFunctor.obj M₂ :=
      ObjectProperty.homMk (chartLocalIso hf hf' (E y) (E' y) (kE y) (heE y).w θE).hom
    have hrA_w : (gm y ≫ pA) ≫ A.e = (E y).e := by rw [Category.assoc, hgm y]
    have hrA'_w : (gm' y ≫ pA') ≫ A'.e = (E' y).e := by
      rw [Category.assoc]; exact hkY_pb.lift_snd _ _ _
    have hkA_eq : (gm' y ≫ pA') ≫ kA = kE y ≫ (gm y ≫ pA) := by
      have h := congrArg (· ≫ pA) (hgm'_pb y).w.symm
      simpa only [kY, pA, Category.assoc, pullback.lift_fst] using h
    have hrD_w : (gm y ≫ pD) ≫ D.e = (E y).e := by
      rw [Category.assoc, ← pullback.condition, hgm y]
    have hrD'_w : (gm' y ≫ pD') ≫ D'.e = (E' y).e := by
      rw [Category.assoc, ← pullback.condition]; exact hkY_pb.lift_snd _ _ _
    have hkD_eq : (gm' y ≫ pD') ≫ kD = kE y ≫ (gm y ≫ pD) := by
      have h := congrArg (· ≫ pD) (hgm'_pb y).w.symm
      simpa only [kY, pD, Category.assoc, pullback.lift_snd] using h
    haveI : Etale (gm y ≫ pA) := by
      haveI : Etale ((gm y ≫ pA) ≫ A.e) := by rw [hrA_w]; exact (E y).etale
      exact Stacks.AlgebraicGeometry.Etale.of_comp_right (gm y ≫ pA) A.e
    haveI : Etale (gm' y ≫ pA') := by
      haveI : Etale ((gm' y ≫ pA') ≫ A'.e) := by rw [hrA'_w]; exact (E' y).etale
      exact Stacks.AlgebraicGeometry.Etale.of_comp_right (gm' y ≫ pA') A'.e
    haveI : Etale (gm y ≫ pD) := by
      haveI : Etale ((gm y ≫ pD) ≫ D.e) := by rw [hrD_w]; exact (E y).etale
      haveI : Etale D.e := D.etale
      exact Stacks.AlgebraicGeometry.Etale.of_comp_right (gm y ≫ pD) D.e
    haveI : Etale (gm' y ≫ pD') := by
      haveI : Etale ((gm' y ≫ pD') ≫ D'.e) := by rw [hrD'_w]; exact (E' y).etale
      haveI : Etale D'.e := D'.etale
      exact Stacks.AlgebraicGeometry.Etale.of_comp_right (gm' y ≫ pD') D'.e
    have hEqA : pullHom sA (gm' y ≫ pA') (E' y).e (E' y).e hrA'_w hrA'_w = sE :=
      pullHom_chartLocalIso_eq A (E y) A' (E' y) kA lA hdA heA hlA hiA
        (kE y) (lE y) (hdE y) (heE y) (hlE y) (hiE y)
        (gm y ≫ pA) (gm' y ≫ pA') hrA_w hrA'_w hkA_eq sA hsA sE rfl
    have hEqD : pullHom sD (gm' y ≫ pD') (E' y).e (E' y).e hrD'_w hrD'_w = sE :=
      pullHom_chartLocalIso_eq D (E y) D' (E' y) kD lD hdD heD hlD hiD
        (kE y) (lE y) (hdE y) (heE y) (hlE y) (hiE y)
        (gm y ≫ pD) (gm' y ≫ pD') hrD_w hrD'_w hkD_eq sD hsD sE rfl
    rw [map_eq_pullHom _ (gm' y) (E' y).e (E' y).e (hkY_pb.lift_snd _ _ _) (hkY_pb.lift_snd _ _ _),
        map_eq_pullHom _ (gm' y) (E' y).e (E' y).e (hkY_pb.lift_snd _ _ _) (hkY_pb.lift_snd _ _ _),
        hL_pull, hR_pull, hEqA, hEqD]
  let u : Z ⟶ Y' := pullback.lift hA hD hZ
  have huA : u ≫ pA' = hA := pullback.lift_fst hA hD hZ
  have huD : u ≫ pD' = hD := pullback.lift_snd hA hD hZ
  have hu_e : u ≫ (pA' ≫ A'.e) = hA ≫ A'.e := by rw [← Category.assoc, huA]
  have hpull_congr :
      ∀ {W : Scheme.{u}} {f₁ : W ⟶ C'}
        (s : (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
          (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₂)
        {a b : Z ⟶ W} (hab : a = b) (g₀ : Z ⟶ C') (ha : a ≫ f₁ = g₀) (hb : b ≫ f₁ = g₀),
        pullHom s a g₀ g₀ ha ha = pullHom s b g₀ g₀ hb hb := by
    intro W f₁ s a b hab g₀ ha hb
    subst hab
    rfl
  have h1 : pullHom (pullHom sA pA' (pA' ≫ A'.e) (pA' ≫ A'.e) rfl rfl) u
      (hA ≫ A'.e) (hA ≫ A'.e) hu_e hu_e =
      pullHom sA hA (hA ≫ A'.e) (hA ≫ A'.e) rfl rfl := by
    rw [pullHom_pullHom]
    exact hpull_congr sA huA (hA ≫ A'.e) _ _
  have h2 : pullHom (pullHom sD pD' (pA' ≫ A'.e) (pA' ≫ A'.e)
        pullback.condition.symm pullback.condition.symm) u
      (hA ≫ A'.e) (hA ≫ A'.e) hu_e hu_e =
      pullHom sD hD (hA ≫ A'.e) (hA ≫ A'.e) hZ.symm hZ.symm := by
    rw [pullHom_pullHom]
    exact hpull_congr sD huD (hA ≫ A'.e) _ _
  exact h1.symm.trans ((congrArg (fun ψ => pullHom ψ u (hA ≫ A'.e) (hA ≫ A'.e) hu_e hu_e) hY').trans h2)

/-- Missing transfer input for gluing: a global comparison whose chart
comparison agrees with the chosen normalized comparison on one base-changed
pair over each chart of `f` agrees with the chosen normalized comparison on
every related pair. On a common étale refinement of the two chart spaces both
sides are normalized, hence equal by `existsUnique_isNormalizedLCIBaseChange`,
and the identifications are
`schemeNodalDualizingLine_chartComparison_transition`. -/
private lemma chartComparison_eq_chosen_of_exists_bc
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g)
    (b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (hb : ∀ (A : LCICurveChart f), ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
      (l : A'.P ⟶ A.P) (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
      (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l),
        schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w =
          (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose) :
    ∀ (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
      (l : A'.P ⟶ A.P) (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
      (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l),
        schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w =
          (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose := by
  classical
  letI := hf
  letI := hf'
  choose D' kD lD hdD heD hlD hiD hbcD using hb
  intro A A' k l hd he hl hi
  let M₁ := dualizingPullbackObj (S' := S') (C' := C') (gC := gC) hf
  let M₂ := dualizingObj hf'
  let θA := (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose
  let sA : (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj M₁ ⟶
      (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj M₂ :=
    ObjectProperty.homMk (chartLocalIso hf hf' A A' k he.w θA).hom
  let φ : M₁ ⟶ M₂ := ObjectProperty.homMk b.hom
  let sb : (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj M₁ ⟶
      (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.obj M₂ :=
    (invertibleSheafPseudofunctor.map A'.e.op.toLoc).toFunctor.map φ
  let Z : LCICurveChart f → Scheme.{u} := fun D => pullback A'.e (D' D).e
  let pA : ∀ D, Z D ⟶ A'.W := fun D => pullback.fst A'.e (D' D).e
  let pD : ∀ D, Z D ⟶ (D' D).W := fun D => pullback.snd A'.e (D' D).e
  have hCover : Sieve.ofArrows Z pA ∈ Scheme.etaleTopology A'.W := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun D =>
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback A'.e (D' D).e).flip (D' D).etale⟩
    intro x
    obtain ⟨D, gm, hgm, y, hy⟩ := nodalChart_refinement_cover f (𝟙 C) (gC (A'.e x))
    have hxC : gC (A'.e x) ∈ Set.range D.e := by
      rw [← hgm]
      exact ⟨y, hy⟩
    have hxC' : A'.e x ∈ Set.range (D' D).e := by
      rw [Scheme.Pullback.range_snd_of_isPullback (heD D)]
      exact hxC
    refine ⟨D, ?_⟩
    rw [Scheme.Pullback.range_snd_of_isPullback (IsPullback.of_hasPullback A'.e (D' D).e).flip]
    exact hxC'
  have hPre : invertibleSheafPseudofunctor.IsPrestackFor (Presieve.ofArrows Z pA) :=
    etale_invertible_sheaf_isPrestackFor pA hCover
  have hs_eq : sb = sA := by
    apply Pseudofunctor.IsPrestackFor.hom_ext hPre
    intro T r hr
    obtain ⟨D⟩ := hr
    let θD := (existsUnique_isNormalizedLCIBaseChange hf hf' hsq D (D' D) (kD D) (lD D)
      (hdD D) (heD D) (hlD D) (hiD D)).exists.choose
    let sD : (invertibleSheafPseudofunctor.map (D' D).e.op.toLoc).toFunctor.obj M₁ ⟶
        (invertibleSheafPseudofunctor.map (D' D).e.op.toLoc).toFunctor.obj M₂ :=
      ObjectProperty.homMk (chartLocalIso hf hf' D (D' D) (kD D) (heD D).w θD).hom
    have hsD_eq : (invertibleSheafPseudofunctor.map (D' D).e.op.toLoc).toFunctor.map φ = sD := by
      have hchart : chartLocalIso hf hf' D (D' D) (kD D) (heD D).w
          (schemeNodalDualizingLine_chartComparison hf hf' b D (D' D) (kD D) (heD D).w) =
          (Scheme.Modules.pullback (D' D).e).mapIso b := by
        rw [schemeNodalDualizingLine_chartComparison_def]
        apply Iso.ext
        simp [chartLocalIso, Scheme.Modules.pullbackCongr, eqToIso.hom]
      have hpull : (Scheme.Modules.pullback (D' D).e).map b.hom =
          (chartLocalIso hf hf' D (D' D) (kD D) (heD D).w θD).hom := by
        dsimp only [θD]
        rw [← hbcD D]
        exact (congrArg Iso.hom hchart).symm
      exact congrArg ObjectProperty.homMk hpull
    have hcomm := chartLocalIso_pullHom_common hf hf' hsq A D A' (D' D)
      k l hd he hl hi (kD D) (lD D) (hdD D) (heD D) (hlD D) (hiD D)
      sA rfl sD rfl (pA D) (pD D) pullback.condition
    have h1 : pullHom sb (pA D) (pA D ≫ A'.e) (pA D ≫ A'.e) rfl rfl =
        pullHom sA (pA D) (pA D ≫ A'.e) (pA D ≫ A'.e) rfl rfl := by
      rw [hcomm, ← hsD_eq]
      rw [Pseudofunctor.pullHom_map φ A'.e (pA D) (pA D ≫ A'.e) rfl]
      rw [Pseudofunctor.pullHom_map φ (D' D).e (pD D) (pA D ≫ A'.e)
        pullback.condition.symm]
    rw [map_eq_pullHom sb (pA D) (pA D ≫ A'.e) (pA D ≫ A'.e) rfl rfl,
        map_eq_pullHom sA (pA D) (pA D ≫ A'.e) (pA D ≫ A'.e) rfl rfl, h1]
  have hpullA : (Scheme.Modules.pullback A'.e).map b.hom =
      (chartLocalIso hf hf' A A' k he.w θA).hom :=
    congrArg (fun ψ => ψ.hom) hs_eq
  rw [schemeNodalDualizingLine_chartComparison_def]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [hpullA]
  simp [chartLocalIso, Scheme.Modules.pullbackCongr, eqToIso.hom, θA]

/-- Missing gluing input: the normalized chart comparisons
`existsUnique_isNormalizedLCIBaseChange` on the base-changed covering family of
charts glue, via étale descent for morphisms of the glued line (compatibilities
are `schemeNodalDualizingLine_chartComparison_transition`), to an isomorphism
whose chart comparison on every related pair is the chosen normalized one. -/
private lemma exists_dualizingLine_chartComparison_eq_isNormalizedLCIBaseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g) :
    ∃ b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf',
      ∀ (A : LCICurveChart f) (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
        (l : A'.P ⟶ A.P) (hd : A.d = A'.d) (he : IsPullback k A'.e A.e gC)
        (hl : IsPullback l A'.p A.p g) (hi : IsPullback k A'.i A.i l),
          schemeNodalDualizingLine_chartComparison hf hf' b A A' k he.w =
            (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose := by
  classical
  letI := hf
  letI := hf'
  have bc : ∀ A : LCICurveChart f, ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W)
      (l : A'.P ⟶ A.P), A.d = A'.d ∧ IsPullback k A'.e A.e gC ∧
        IsPullback l A'.p A.p g ∧ IsPullback k A'.i A.i l :=
    fun A => lciCurveChart_exists_baseChange hsq A
  choose A' k l hd he hl hi using bc
  have hCover : Sieve.ofArrows (fun A => (A' A).W) (fun A => (A' A).e) ∈
      Scheme.etaleTopology C' := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun A => (A' A).etale⟩
    intro x
    obtain ⟨A, gm, hgm, y, hy⟩ := nodalChart_refinement_cover f (𝟙 C) (gC x)
    have hx : gC x ∈ Set.range A.e := by
      rw [← hgm]
      exact ⟨y, hy⟩
    refine ⟨A, ?_⟩
    rw [Scheme.Pullback.range_snd_of_isPullback (he A)]
    exact hx
  let M₁ := dualizingPullbackObj (S' := S') (C' := C') (gC := gC) hf
  let M₂ := dualizingObj hf'
  let θ : ∀ A : LCICurveChart f,
      (Scheme.Modules.pullback (k A)).obj Line[A] ≅ Line[(A' A)] :=
    fun A => (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A (A' A) (k A) (l A)
      (hd A) (he A) (hl A) (hi A)).exists.choose
  let sAiso : ∀ A : LCICurveChart f,
      (invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.obj M₁ ≅
        (invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.obj M₂ :=
    fun A => ObjectProperty.isoMk
      (P := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (A' A).W)
      (chartLocalIso hf hf' A (A' A) (k A) (he A).w (θ A))
  let sA : ∀ A : LCICurveChart f,
      (invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.obj M₁ ⟶
        (invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.obj M₂ :=
    fun A => (sAiso A).hom
  have hsA : ∀ A : LCICurveChart f,
      (sA A).hom = (chartLocalIso hf hf' A (A' A) (k A) (he A).w (θ A)).hom :=
    fun A => rfl
  haveI : invertibleSheafPseudofunctor.IsPrestack Scheme.etaleTopology :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.invertibleSheafPseudofunctor_isPrestack_etale
  let R : Sieve C' := Sieve.ofArrows (fun A => (A' A).W) (fun A => (A' A).e)
  have hex : ∀ {T : Scheme.{u}} (g : T ⟶ C'), R g →
      ∃ (A : LCICurveChart f) (h : T ⟶ (A' A).W), g = h ≫ (A' A).e :=
    fun {T} g hg => (Sieve.mem_ofArrows_iff _ _ g).mp hg
  let Aof : ∀ {T : Scheme.{u}} (g : T ⟶ C'), R g → LCICurveChart f :=
    fun {T} g hg => Classical.choose (hex g hg)
  let hof : ∀ {T : Scheme.{u}} (g : T ⟶ C') (hg : R g), T ⟶ (A' (Aof g hg)).W :=
    fun {T} g hg => Classical.choose (Classical.choose_spec (hex g hg))
  let heof : ∀ {T : Scheme.{u}} (g : T ⟶ C') (hg : R g), g = hof g hg ≫ (A' (Aof g hg)).e :=
    fun {T} g hg => Classical.choose_spec (Classical.choose_spec (hex g hg))
  let s : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ C') (hg : R g),
      (invertibleSheafPseudofunctor.map g.op.toLoc).toFunctor.obj M₁ ⟶
        (invertibleSheafPseudofunctor.map g.op.toLoc).toFunctor.obj M₂ :=
    fun ⦃T⦄ g hg =>
      pullHom (sA (Aof g hg)) (hof g hg) g g (heof g hg).symm (heof g hg).symm
  have hs : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ C') (hg : R g) ⦃T' : Scheme.{u}⦄
      (h : T' ⟶ T) (g' : T' ⟶ C') (hg' : R g') (e : h ≫ g = g'),
      pullHom (s g hg) h g' g' e e = s g' hg' := by
    intro T g hg T' h g' hg' e
    have eq1 : (h ≫ hof g hg) ≫ (A' (Aof g hg)).e = g' := by
      rw [Category.assoc, ← heof g hg, e]
    have hZ : (h ≫ hof g hg) ≫ (A' (Aof g hg)).e =
        hof g' hg' ≫ (A' (Aof g' hg')).e :=
      eq1.trans (heof g' hg')
    have step1 : pullHom (s g hg) h g' g' e e =
        pullHom (sA (Aof g hg)) (h ≫ hof g hg) g' g' eq1 eq1 := by
      show pullHom (pullHom (sA (Aof g hg)) (hof g hg) g g (heof g hg).symm (heof g hg).symm)
          h g' g' e e =
        pullHom (sA (Aof g hg)) (h ≫ hof g hg) g' g' eq1 eq1
      rw [pullHom_pullHom]
    have step2 : s g' hg' = pullHom (sA (Aof g' hg')) (hof g' hg') g' g'
        (heof g' hg').symm (heof g' hg').symm := rfl
    rw [step1, step2]
    subst eq1
    exact chartLocalIso_pullHom_common hf hf' hsq (Aof g hg)
      (Aof ((h ≫ hof g hg) ≫ (A' (Aof g hg)).e) hg')
      (A' (Aof g hg)) (A' (Aof ((h ≫ hof g hg) ≫ (A' (Aof g hg)).e) hg'))
      (k _) (l _) (hd _) (he _) (hl _) (hi _)
      (k _) (l _) (hd _) (he _) (hl _) (hi _)
      (sA _) (hsA _) (sA _) (hsA _) (h ≫ hof g hg)
      (hof ((h ≫ hof g hg) ≫ (A' (Aof g hg)).e) hg') hZ
  obtain ⟨φ, hφ⟩ := Pseudofunctor.IsPrestack.exists_map_eq (F := invertibleSheafPseudofunctor)
    hCover s hs
  haveI : ∀ A : LCICurveChart f, IsIso (sA A) := fun A => Iso.isIso_hom (sAiso A)
  haveI : IsIso φ := by
    apply Pseudofunctor.IsPrestack.isIso_of_isIso_map hCover φ
    intro Z g hg
    rw [hφ g hg]
    show IsIso (pullHom (sA (Aof g hg)) (hof g hg) g g (heof g hg).symm (heof g hg).symm)
    infer_instance
  let b : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf' :=
    { hom := φ.hom
      inv := (inv φ).hom
      hom_inv_id := congrArg (fun ψ : M₁ ⟶ M₁ => ψ.hom) (IsIso.hom_inv_id φ)
      inv_hom_id := congrArg (fun ψ : M₂ ⟶ M₂ => ψ.hom) (IsIso.inv_hom_id φ) }
  have hbc : ∀ A : LCICurveChart f,
      schemeNodalDualizingLine_chartComparison hf hf' b A (A' A) (k A) (he A).w = θ A := by
    intro A
    have hgA : R (A' A).e := Sieve.ofArrows_mk _ _ A
    have hpull : (Scheme.Modules.pullback (A' A).e).map b.hom =
        (chartLocalIso hf hf' A (A' A) (k A) (he A).w (θ A)).hom := by
      have h1 := hφ (A' A).e hgA
      have h2 : ((invertibleSheafPseudofunctor.map (A' A).e.op.toLoc).toFunctor.map φ).hom =
          (pullHom (sA (Aof (A' A).e hgA)) (hof (A' A).e hgA) (A' A).e (A' A).e
            (heof (A' A).e hgA).symm (heof (A' A).e hgA).symm).hom :=
        congrArg (fun ψ => ψ.hom) h1
      have h3 := chartLocalIso_pullHom_common hf hf' hsq A (Aof (A' A).e hgA)
        (A' A) (A' (Aof (A' A).e hgA)) (k A) (l A) (hd A) (he A) (hl A) (hi A)
        (k _) (l _) (hd _) (he _) (hl _) (hi _)
        (sA A) (hsA A) (sA _) (hsA _) (𝟙 (A' A).W) (hof (A' A).e hgA)
        (by rw [Category.id_comp]; exact heof (A' A).e hgA)
      have h3' : pullHom (sA A) (𝟙 (A' A).W) (A' A).e (A' A).e
            (Category.id_comp _) (Category.id_comp _) =
          pullHom (sA (Aof (A' A).e hgA)) (hof (A' A).e hgA) (A' A).e (A' A).e
            (heof (A' A).e hgA).symm (heof (A' A).e hgA).symm := h3
      rw [pullHom_id] at h3'
      exact h2.trans ((congrArg (fun ψ => ψ.hom) h3'.symm).trans (hsA A))
    rw [schemeNodalDualizingLine_chartComparison_def]
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [hpull]
    simp [chartLocalIso, Scheme.Modules.pullbackCongr, eqToIso.hom]
  refine ⟨b, ?_⟩
  apply chartComparison_eq_chosen_of_exists_bc hf hf' hsq b
  intro A
  exact ⟨A' A, k A, l A, hd A, he A, hl A, hi A, hbc A⟩

/-- For one Cartesian square of prestable families there is exactly one isomorphism from the
pullback of the dualizing line to the dualizing line of the base change that is normalized on
every pair of base-changed étale lci charts. -/
@[blueprint "dualizing_line_normalized_comparison"]
theorem schemeNodalDualizingLine_normalizedComparison_existsUnique
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hsq : IsPullback gC f' f g) :
    let ω {T D : Scheme.{u}} (q : D ⟶ T) (hq : PrestableFamily q) :=
      @schemeNodalDualizingLine T T D (𝟙 T) q q (Category.comp_id q) hq
    ∃! b : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' hf',
      IsNormalizedDualizingLineComparison g gC hsq hf hf' b := by
  obtain ⟨b, hb⟩ := exists_dualizingLine_chartComparison_eq_isNormalizedLCIBaseChange hf hf' hsq
  refine ⟨b, ?_, ?_⟩
  · change IsNormalizedDualizingLineComparison g gC hsq hf hf' b
    rw [isNormalizedDualizingLineComparison_iff]
    intro A A' k l hd he hl hi
    rw [hb A A' k l hd he hl hi]
    exact (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose_spec
  · intro b' hb'
    exact schemeNodalDualizingLine_normalizedComparison_unique hf hf' hsq b' b hb'
      ((isNormalizedDualizingLineComparison_iff g gC hsq hf hf' b).mpr
        (fun A A' k l hd he hl hi => by
          rw [hb A A' k l hd he hl hi]
          exact (existsUnique_isNormalizedLCIBaseChange hf hf' hsq A A' k l hd he hl hi).exists.choose_spec))

end HodgeAtoms
