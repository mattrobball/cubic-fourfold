module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The comparison of the actual chart lines obtained by taking the determinant
of the base-change map on ambient differentials and the inverse dual determinant
on the conormal term. The term comparisons are tested on affine presentations. -/
@[blueprint "normalized_lci_base_change"]
noncomputable def IsNormalizedLCIBaseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
    {A : LCICurveChart f} {A' : LCICurveChart f'}
    (g : S' ⟶ S) (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P) (hd : A.d = A'.d)
    (θ : (Scheme.Modules.pullback k).obj Line[A] ≅ Line[A']) : Prop :=
  let Ω {X Y : Scheme.{u}} (p : X ⟶ Y) : X.Modules :=
    let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      Y.sheaf X.sheaf).symm ⟨p.c⟩
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let E₀ := (Scheme.Modules.pullback A.i).obj (Ω A.p)
  let E₁ : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ A.i (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj
  let E₀' := (Scheme.Modules.pullback A'.i).obj (Ω A'.p)
  let E₁' : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ A'.i (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj
  let D := (SheafOfModules.exteriorPower A.W.sheaf A.d).obj E₀
  let N := (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj E₁
  let D' := (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj E₀'
  let N' := (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj E₁'
  let F := Scheme.Modules.pullback k
  let cmp := (Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app E₁
  ∃ (e₀ : F.obj E₀ ≅ E₀') (e₁ : F.obj E₁ ≅ E₁') (hn : IsIso cmp)
    (hq : N.IsQuasicoherent),
    (letI := hq
     letI : Closed (C := A.W.Modules) N := MonoidalClosed.closed (C := A.W.Modules) N
     let detE₀ : F.obj D ⟶ D' :=
       (Scheme.Modules.pullbackExteriorPowerComparison k A.d).app E₀ ≫
         (SheafOfModules.exteriorPower A'.W.sheaf A.d).map e₀.hom ≫
         eqToHom (congrArg (fun n => (SheafOfModules.exteriorPower A'.W.sheaf n).obj E₀') hd)
     let detE₁ : F.obj N ≅ N' :=
       @asIso _ _ _ _ cmp hn ≪≫
         (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).mapIso e₁ ≪≫
         eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower A'.W.sheaf (n - 1)).obj E₁') hd)
     let dual : F.obj ((ihom N).obj (𝟙_ A.W.Modules)) ⟶ (ihom N').obj (𝟙_ A'.W.Modules) :=
       ((AlgebraicGeometry.Scheme.Modules.pullback k).ihomComparison N).app (𝟙_ A.W.Modules) ≫
         (ihom (F.obj N)).map (Scheme.Modules.pullbackObjUnitIso k).hom ≫
         ((MonoidalClosed.internalHom.mapIso detE₁.symm.op).app (𝟙_ A'.W.Modules)).hom
     F.map (eqToHom (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
         A.conormalRank).symm) ≫ θ.hom ≫
       eqToHom (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
         A'.conormalRank) =
       Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules)) ≫
       (detE₀ ⊗ₘ dual)) ∧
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
          ((Algebra.Extension.Cotangent.map φ).liftBaseChange L)

end HodgeAtoms
