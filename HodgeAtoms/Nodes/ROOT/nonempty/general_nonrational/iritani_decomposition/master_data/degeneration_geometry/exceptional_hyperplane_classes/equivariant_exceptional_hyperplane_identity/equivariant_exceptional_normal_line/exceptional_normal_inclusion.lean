module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.flf_dual_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_geometry_inclusion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "P1" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pback" => Scheme.Modules.pullback
local notation "pc" => Scheme.Modules.pullbackComp
local notation "dm[" f "]" => (MonoidalClosed.pre f).app (𝟙_ _)

/-- The torus character of weight `n` on the one dimensional split torus. -/
local notation "chr[" n "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) n)) 1))

/-- The equivariance of a map to a dual line bundle, with the base scheme written as the
underlying scheme of the object over the point. -/
private theorem dualEquivarianceForm
    {V : Scheme.{0}} {pV : V ⟶ S} [ModObj T (Over.mk pV)]
    {A B : InvertibleSheaf V}
    (linA : CoherentLinearizationGeneral (G := T) pV A.obj)
    (linB : CoherentLinearizationGeneral (G := T) pV B.obj)
    (dB : B.obj ⟶ SheafOfModules.dual A.obj)
    (h : ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map dB ≫
        (flfDualCompare (ModObj.smul (M := T) (X := Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree V).obj A)).hom) ≫
          dm[linA.pullbackIso.inv] =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map dB ≫
        (flfDualCompare (snd T (Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree V).obj A)).hom) :
    ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map dB ≫
        (flfDualCompare (ModObj.smul (M := T) (X := Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree (Over.mk pV).left).obj A)).hom) ≫
          dm[linA.pullbackIso.inv] =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map dB ≫
        (flfDualCompare (snd T (Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree (Over.mk pV).left).obj A)).hom :=
  h

/-- The tautological inclusion on the exceptional divisor is equivariant, stated with the
linearizations exactly as the construction of the equivariant data produces them. -/
theorem exceptionalNormalInclusion
    {X : Over S} {Z0 I0 U V : Scheme.{0}}
    (ζ : Z0 ⟶ X.left) [IsClosedImmersion ζ]
    (i : I0 ⟶ (X ⊗ P1).left) [IsClosedImmersion i]
    (eZ : I0 ⟶ Z0) (fZ : Z0 ⟶ S)
    {pW : U ⟶ S} {pV : V ⟶ S}
    [instW : ModObj T (Over.mk pW)] [instV : ModObj T (Over.mk pV)]
    (j : V ⟶ U) [IsClosedImmersion j] (hj : j ≫ pW = pV)
    {tJ : (T ⊗ Over.mk pV).left ⟶ (T ⊗ Over.mk pW).left}
    (htJ : (T ◁ Over.homMk (U := Over.mk pV) (V := Over.mk pW) j hj).left = tJ)
    (ha : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ j =
      tJ ≫ (ModObj.smul (M := T) (X := Over.mk pW)).left)
    (hq : (snd T (Over.mk pV)).left ≫ j = tJ ≫ (snd T (Over.mk pW)).left)
    (bl : U ⟶ (X ⊗ P1).left)
    (ψ : Over.mk pW ⟶ P1)
    (hψl : ψ.left = bl ≫ (snd X P1).left)
    (hψ : (ModObj.smul (M := T) (X := Over.mk pW)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left)
    (hβ : (ModObj.smul (M := T) (X := Over.mk pW)).left ≫ bl ≫ (fst X P1).left =
      (snd T (Over.mk pW)).left ≫ bl ≫ (fst X P1).left)
    (πC : V ⟶ I0)
    (sq : IsPullback j πC bl i)
    (hx : i ≫ (fst X P1).left = eZ ≫ ζ)
    (ht : i ≫ (snd X P1).left = (eZ ≫ fZ) ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    {N : Z0.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (m : ζ.conormal.obj ≅ SheafOfModules.dual N)
    (split : (pback eZ).obj (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ⟶ i.conormal.obj)
    (hsplit1 : (pback eZ).map (m.hom ≫ dm[(biprod.fst : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ N)]) ≫ split =
      Stack.conormalSquareMap hx)
    (e : V ⟶ Scheme.Modules.projectiveBundle (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)
    (hp : e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj = πC ≫ eZ)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pV)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) =
      (snd T (Over.mk pV)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj))
    {J : U.IdealSheafData} (hJ : J.IsEffectiveCartier) (hJker : j.ker = J)
    (linW : CoherentLinearizationGeneral (G := T) pW hJ.toInvertibleSheaf.obj)
    (hlw : linW.pullbackIso.hom ≫
          (pback (snd T (Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (snd T (Over.mk pW)).left).hom =
        (pback (ModObj.smul (M := T) (X := Over.mk pW)).left).map
            (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι) ≫
          (pullbackObjUnitIso (ModObj.smul (M := T) (X := Over.mk pW)).left).hom)
    (linM : CoherentLinearizationGeneral (G := T) pV
      (((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj))
    (hlinM : linM.pullbackIso.hom =
        (pullbackComp (ModObj.smul (M := T) (X := Over.mk pV)).left j).hom.app
            hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr ha).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp tJ (ModObj.smul (M := T) (X := Over.mk pW)).left).inv.app
            hJ.toInvertibleSheaf.obj ≫
          (pback tJ).map linW.pullbackIso.hom ≫
          (pullbackComp tJ (snd T (Over.mk pW)).left).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackCongr hq.symm).hom.app hJ.toInvertibleSheaf.obj ≫
          (pullbackComp (snd T (Over.mk pV)).left j).inv.app hJ.toInvertibleSheaf.obj)
    (iso : ((InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf).obj ≅ ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hrees : ((pc πC eZ).inv.app _ ≫ (pback πC).map split ≫
        Stack.conormalCartesianMap sq ≫ j.conormalObjIsoPullbackKer.hom ≫
          (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf hJker).trans
            hJ.toInvertibleSheaf_obj.symm))) ≫ iso.hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app _ ≫ (pc e _).inv.app _ ≫
        (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (linA : CoherentLinearizationGeneral (G := T) pV ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hiso : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map iso.hom ≫
        linA.pullbackIso.hom =
      linM.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map iso.hom)
    (hN : Scheme.Modules.isFiniteLocallyFree Z0 N)
    (linB : CoherentLinearizationGeneral (G := T) pV ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (dB : ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ≅ SheafOfModules.dual ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hdB : dB.hom = eqToHom (InvertibleSheaf.pullback_obj_obj e
          (Stack.schemeTautologicalLine (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
        (pback e).map (eqToHom (InvertibleSheaf.dual_obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) ≫
        (flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).hom)
    (hlinB : ((pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map dB.hom ≫
        (flfDualCompare (ModObj.smul (M := T) (X := Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom) ≫
          dm[linA.pullbackIso.inv] =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map dB.hom ≫
        (flfDualCompare (snd T (Over.mk pV)).left
          ((InvertibleSheaf.toFiniteLocallyFree V).obj ((InvertibleSheaf.pullback e).obj (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom)
    (linE : CoherentLinearizationGeneral (G := T) pV ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)))
    (h1 : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inl : N ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))) ≫
          linE.pullbackIso.hom =
      ((pc (ModObj.smul (M := T) (X := Over.mk pV)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫
        (pc (snd T (Over.mk pV)).left _).inv.app _) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inl : N ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))))
    (htime : (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
      let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
      let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
      let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
      let R0 := CommRingCat.of (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
      let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0
        Nat.zero_lt_one
      let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
      let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
      let a0 : P0 ⟶ (P1).left :=
        pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
      let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
        (HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
      ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0)
        (hz0 : z0 ≫ a0 = (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
        (hm : t ∈ z0.ker.sections ⊤),
        letI := hz0cl
        ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
        u0.app ⊤ (1 : Γ(S, ⊤)) =
          Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
            (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
        ∃ (hzcl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left),
          letI := hzcl
          ∃ (u : 𝟙_ (Scheme.Modules S) ⟶
              (Scheme.Hom.conormal (scalingActionEndpoint (B := S) (0 : Fin 2)).left).obj),
          (u ≫ (Scheme.Modules.pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
              (i := (scalingActionEndpoint (B := S) (0 : Fin 2)).left) (i' := z0) (q := a0)
              (h := 𝟙 S) (hz0.trans (Category.id_comp _).symm) = u0) ∧
          (pback eZ).map (dm[(biprod.snd : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)]) ≫ split =
            (pback eZ).map ((λ_ (SheafOfModules.dual (𝟙_ Z0.Modules))).inv ≫
              (CategoryTheory.ihom.ev (𝟙_ Z0.Modules)).app (𝟙_ Z0.Modules)) ≫
            (Scheme.Modules.pullbackObjUnitIso eZ).hom ≫
            (Scheme.Modules.pullbackObjUnitIso (eZ ≫ fZ)).inv ≫
            (pback (eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht))
    (h2 : (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inr : 𝟙_ Z0.Modules ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))) ≫ linE.pullbackIso.hom =
      ((pc (ModObj.smul (M := T) (X := Over.mk pV)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫
        (pc (snd T (Over.mk pV)).left _).inv.app _) ≫
        Scheme.Modules.globalSectionsSmul
          ((pback (snd T (Over.mk pV)).left).obj ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (𝟙_ Z0.Modules)))
          ((fst T (Over.mk pV)).left.appTop.hom chr[-1]) ≫
        (pback (snd T (Over.mk pV)).left).map
          ((pback (e ≫ Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map (biprod.inr : 𝟙_ Z0.Modules ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)))) :
    (pback (ModObj.smul (M := T) (X := Over.mk pV)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) ≫
        linE.pullbackIso.hom =
      linB.pullbackIso.hom ≫ (pback (snd T (Over.mk pV)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) := by
  have key := exceptionalInclusion_equivariant_of_divisor (W := Over.mk pW) (D := Over.mk pV)
    (N := N) (Li := hJ.toInvertibleSheaf)
    ζ (fst X P1).left i eZ (Over.homMk j hj) j rfl tJ htJ ha hq bl hβ πC sq hx hE
    m
    biprod.fst split hsplit1 e hp hbase
    (eqToIso ((congrArg Scheme.IdealSheafData.sheaf hJker).trans hJ.toInvertibleSheaf_obj.symm))
    (eqToHom hJ.toInvertibleSheaf_obj ≫ J.sheafι)
    (kerIdealInclusion J _ hJker hJ.toInvertibleSheaf_obj) linW.pullbackIso.hom
    (by as_aux_lemma => exact hlw)
    linM.pullbackIso.hom (by as_aux_lemma => exact hlinM) iso
    (by as_aux_lemma => simp only [eqToIso.hom]; exact hrees) linA.pullbackIso
    (by as_aux_lemma => exact hiso) (snd X P1).left fZ ψ hψl hψ ht
    biprod.snd hN biprod.inl biprod.inr
    biprod.total linB.pullbackIso.hom dB.hom hdB
    (by as_aux_lemma => exact dualEquivarianceForm linA linB dB.hom hlinB) linE.pullbackIso.hom
    (by as_aux_lemma => exact h1) htime (by as_aux_lemma => exact h2)
  as_aux_lemma => exact key

end HodgeAtoms
