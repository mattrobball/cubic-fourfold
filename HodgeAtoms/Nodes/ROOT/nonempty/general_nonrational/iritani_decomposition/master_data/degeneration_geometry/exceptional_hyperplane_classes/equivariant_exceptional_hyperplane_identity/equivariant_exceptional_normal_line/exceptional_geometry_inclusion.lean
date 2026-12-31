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
import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_inclusion_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_summand_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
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

/-- The inclusion of an ideal sheaf, transported along equalities of ideal sheaves. -/
theorem kerIdealInclusion {U : Scheme.{0}} (J K : U.IdealSheafData) (h : K = J) {L : U.Modules}
    (hL : L = J.sheaf) :
    (eqToIso ((congrArg Scheme.IdealSheafData.sheaf h).trans hL.symm)).hom ≫
      eqToHom hL ≫ J.sheafι = K.sheafι := by
  subst h hL
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The tautological inclusion on the exceptional divisor is equivariant for the linearizations
built from the equivariant exceptional geometry. -/
theorem exceptionalInclusion_equivariant_of_geometry
    {Z0 X0 Yp I0 : Scheme.{0}}
    (ζ : Z0 ⟶ X0)
    [IsClosedImmersion ζ]
    (β : Yp ⟶ X0)
    (i : I0 ⟶ Yp)
    [IsClosedImmersion i]
    (eZ : I0 ⟶ Z0)
    {W D : Over S}
    [ModObj T W]
    [ModObj T D]
    (iD : D ⟶ W)
    [IsClosedImmersion iD.left]
    (ha : (ModObj.smul (M := T) (X := D)).left ≫ iD.left =
      (T ◁ iD).left ≫ (ModObj.smul (M := T) (X := W)).left)
    (hq : (snd T D).left ≫ iD.left = (T ◁ iD).left ≫ (snd T W).left)
    (bl : W.left ⟶ Yp)
    (hβ : (ModObj.smul (M := T) (X := W)).left ≫ (bl ≫ β) = (snd T W).left ≫ (bl ≫ β))
    (πC : D.left ⟶ I0)
    (sq : IsPullback iD.left πC bl i)
    (hx : i ≫ β = eZ ≫ ζ)
    {N : Z0.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (m : ζ.conormal.obj ≅ SheafOfModules.dual N)
    (pr1 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ N)
    (split : (pback eZ).obj (SheafOfModules.dual
        (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ⟶
      i.conormal.obj)
    (hsplit1 : (pback eZ).map (m.hom ≫ dm[pr1]) ≫ split =
      Stack.conormalSquareMap hx)
    (e : D.left ⟶ Scheme.Modules.projectiveBundle
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)
    (hp : e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj = πC ≫ eZ)
    (hbase : (ModObj.smul (M := T) (X := D)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) =
      (snd T D).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj))
    {L : W.left.Modules}
    (e0 : iD.left.ker.sheaf ≅ L)
    (incl : L ⟶ 𝟙_ W.left.Modules)
    (hincl : e0.hom ≫ incl = iD.left.ker.sheafι)
    (lw : (pback (ModObj.smul (M := T) (X := W)).left).obj L ⟶ (pback (snd T W).left).obj L)
    (hlw : lw ≫ (pback (snd T W).left).map incl ≫
        (Scheme.Modules.pullbackObjUnitIso (snd T W).left).hom =
      (pback (ModObj.smul (M := T) (X := W)).left).map incl ≫
        (Scheme.Modules.pullbackObjUnitIso (ModObj.smul (M := T) (X := W)).left).hom)
    (linM : (pback (ModObj.smul (M := T) (X := D)).left).obj ((pback iD.left).obj L) ⟶
      (pback (snd T D).left).obj ((pback iD.left).obj L))
    (hlinM : linM = (pc (ModObj.smul (M := T) (X := D)).left iD.left).hom.app L ≫
      (Scheme.Modules.pullbackCongr ha).hom.app L ≫
      (pc (T ◁ iD).left (ModObj.smul (M := T) (X := W)).left).inv.app L ≫
      (pback (T ◁ iD).left).map lw ≫ (pc (T ◁ iD).left (snd T W).left).hom.app L ≫
      (Scheme.Modules.pullbackCongr hq.symm).hom.app L ≫
      (pc (snd T D).left iD.left).inv.app L)
    (iso : (pback iD.left).obj L ≅ ((InvertibleSheaf.pullback e).obj
      (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
        (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hrees : ((pc πC eZ).inv.app _ ≫ (pback πC).map split ≫
        Stack.conormalCartesianMap sq ≫ iD.left.conormalObjIsoPullbackKer.hom ≫
          (pback iD.left).map e0.hom) ≫ iso.hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app _ ≫ (pc e _).inv.app _ ≫
        (pback e).map (Stack.schemeDegreeOneQuotient
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (linA : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ≅
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hiso : (pback (ModObj.smul (M := T) (X := D)).left).map iso.hom ≫ linA.hom =
      linM ≫ (pback (snd T D).left).map iso.hom)
    (γ0 : Yp ⟶ (P1).left)
    (fZ : Z0 ⟶ S)
    (ψ : W ⟶ P1)
    (hψl : ψ.left = bl ≫ γ0)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left)
    (ht : i ≫ γ0 = (eZ ≫ fZ) ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    (pr2 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z0 N)
    (j1 : N ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (j2 : 𝟙_ Z0.Modules ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (htot : pr1 ≫ j1 + pr2 ≫ j2 = 𝟙 (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (linB : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (dB : ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      SheafOfModules.dual ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hdB : dB = eqToHom (InvertibleSheaf.pullback_obj_obj e
          (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
        (pback e).map (eqToHom (InvertibleSheaf.dual_obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) ≫
        (flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).hom)
    (hlinB : ((pback (ModObj.smul (M := T) (X := D)).left).map dB ≫
        (flfDualCompare (ModObj.smul (M := T) (X := D)).left
          ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
            (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
              (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom) ≫ dm[linA.inv] =
      linB ≫ (pback (snd T D).left).map dB ≫ (flfDualCompare (snd T D).left
        ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom)
    (linE : (pback (ModObj.smul (M := T) (X := D)).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)) ⟶
      (pback (snd T D).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)))
    (h1 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1))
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
          (pback eZ).map (dm[pr2]) ≫ split =
            (pback eZ).map ((λ_ (SheafOfModules.dual (𝟙_ Z0.Modules))).inv ≫
              (CategoryTheory.ihom.ev (𝟙_ Z0.Modules)).app (𝟙_ Z0.Modules)) ≫
            (Scheme.Modules.pullbackObjUnitIso eZ).hom ≫
            (Scheme.Modules.pullbackObjUnitIso (eZ ≫ fZ)).inv ≫
            (pback (eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht))
    (h2 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        Scheme.Modules.globalSectionsSmul ((pback (snd T D).left).obj ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (𝟙_ Z0.Modules)))
          ((fst T D).left.appTop.hom chr[-1]) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2)) :
    (pback (ModObj.smul (M := T) (X := D)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) ≫ linE =
      linB ≫ (pback (snd T D).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) :=
  exceptionalInclusion_equivariant hN hE j1 j2 pr1 pr2 htot e hbase linA linB dB hdB hlinB linE h1 h2
    (exceptionalSummandN_equivariant ζ β i eZ iD ha hq bl hβ πC sq hx hE m pr1 split hsplit1 e hp hbase e0 incl hincl lw hlw linM hlinM iso hrees linA hiso)
    (exceptionalSummandO_equivariant ζ β γ0 fZ i eZ iD ha hq bl ψ hψl hψ hβ πC sq hx ht hE m pr2 split htime e hp hbase e0 incl hincl lw hlw linM hlinM iso hrees linA hiso)

/-- The inclusion equivariance with the divisor inclusion and its product with the torus named
by free variables, so that they can be given in any equal form. -/
theorem exceptionalInclusion_equivariant_of_divisor
    {Z0 X0 Yp I0 : Scheme.{0}}
    (ζ : Z0 ⟶ X0)
    [IsClosedImmersion ζ]
    (β : Yp ⟶ X0)
    (i : I0 ⟶ Yp)
    [IsClosedImmersion i]
    (eZ : I0 ⟶ Z0)
    {W D : Over S}
    [ModObj T W]
    [ModObj T D]
    (iD : D ⟶ W)
    (j : D.left ⟶ W.left)
    [IsClosedImmersion j]
    (hj : iD.left = j)
    (tJ : (T ⊗ D).left ⟶ (T ⊗ W).left)
    (htJ : (T ◁ iD).left = tJ)
    (ha : (ModObj.smul (M := T) (X := D)).left ≫ j =
      tJ ≫ (ModObj.smul (M := T) (X := W)).left)
    (hq : (snd T D).left ≫ j = tJ ≫ (snd T W).left)
    (bl : W.left ⟶ Yp)
    (hβ : (ModObj.smul (M := T) (X := W)).left ≫ (bl ≫ β) = (snd T W).left ≫ (bl ≫ β))
    (πC : D.left ⟶ I0)
    (sq : IsPullback j πC bl i)
    (hx : i ≫ β = eZ ≫ ζ)
    {N : Z0.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (m : ζ.conormal.obj ≅ SheafOfModules.dual N)
    (pr1 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ N)
    (split : (pback eZ).obj (SheafOfModules.dual
        (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ⟶
      i.conormal.obj)
    (hsplit1 : (pback eZ).map (m.hom ≫ dm[pr1]) ≫ split =
      Stack.conormalSquareMap hx)
    (e : D.left ⟶ Scheme.Modules.projectiveBundle
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)
    (hp : e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj = πC ≫ eZ)
    (hbase : (ModObj.smul (M := T) (X := D)).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj) =
      (snd T D).left ≫ (e ≫ Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj))
    {Li : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left}
    (e0 : j.ker.sheaf ≅ Li.obj)
    (incl : Li.obj ⟶ 𝟙_ W.left.Modules)
    (hincl : e0.hom ≫ incl = j.ker.sheafι)
    (lw : (pback (ModObj.smul (M := T) (X := W)).left).obj Li.obj ⟶ (pback (snd T W).left).obj Li.obj)
    (hlw : lw ≫ (pback (snd T W).left).map incl ≫
        (Scheme.Modules.pullbackObjUnitIso (snd T W).left).hom =
      (pback (ModObj.smul (M := T) (X := W)).left).map incl ≫
        (Scheme.Modules.pullbackObjUnitIso (ModObj.smul (M := T) (X := W)).left).hom)
    (linM : (pback (ModObj.smul (M := T) (X := D)).left).obj (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj Li).obj) ⟶
      (pback (snd T D).left).obj (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj Li).obj))
    (hlinM : linM = (pc (ModObj.smul (M := T) (X := D)).left j).hom.app Li.obj ≫
      (Scheme.Modules.pullbackCongr ha).hom.app Li.obj ≫
      (pc tJ (ModObj.smul (M := T) (X := W)).left).inv.app Li.obj ≫
      (pback tJ).map lw ≫ (pc tJ (snd T W).left).hom.app Li.obj ≫
      (Scheme.Modules.pullbackCongr hq.symm).hom.app Li.obj ≫
      (pc (snd T D).left j).inv.app Li.obj)
    (iso : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj Li).obj ≅ ((InvertibleSheaf.pullback e).obj
      (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
        (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hrees : ((pc πC eZ).inv.app _ ≫ (pback πC).map split ≫
        Stack.conormalCartesianMap sq ≫ j.conormalObjIsoPullbackKer.hom ≫
          (pback j).map e0.hom) ≫ iso.hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app _ ≫ (pc e _).inv.app _ ≫
        (pback e).map (Stack.schemeDegreeOneQuotient
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))
    (linA : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ≅
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hiso : (pback (ModObj.smul (M := T) (X := D)).left).map iso.hom ≫ linA.hom =
      linM ≫ (pback (snd T D).left).map iso.hom)
    (γ0 : Yp ⟶ (P1).left)
    (fZ : Z0 ⟶ S)
    (ψ : W ⟶ P1)
    (hψl : ψ.left = bl ≫ γ0)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left)
    (ht : i ≫ γ0 = (eZ ≫ fZ) ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    (pr2 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z0 N)
    (j1 : N ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (j2 : 𝟙_ Z0.Modules ⟶ (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (htot : pr1 ≫ j1 + pr2 ≫ j2 = 𝟙 (N ⊞ 𝟙_ Z0.Modules : Z0.Modules))
    (linB : (pback (ModObj.smul (M := T) (X := D)).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      (pback (snd T D).left).obj ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (dB : ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj ⟶
      SheafOfModules.dual ((InvertibleSheaf.pullback e).obj
        (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
          (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))).obj)
    (hdB : dB = eqToHom (InvertibleSheaf.pullback_obj_obj e
          (Stack.schemeTautologicalLine (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
        (pback e).map (eqToHom (InvertibleSheaf.dual_obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))) ≫
        (flfDualCompare e ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0))))).hom)
    (hlinB : ((pback (ModObj.smul (M := T) (X := D)).left).map dB ≫
        (flfDualCompare (ModObj.smul (M := T) (X := D)).left
          ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
            (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
              (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom) ≫ dm[linA.inv] =
      linB ≫ (pback (snd T D).left).map dB ≫ (flfDualCompare (snd T D).left
        ((InvertibleSheaf.toFiniteLocallyFree D.left).obj ((InvertibleSheaf.pullback e).obj
          (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))))).hom)
    (linE : (pback (ModObj.smul (M := T) (X := D)).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)) ⟶
      (pback (snd T D).left).obj
        ((pback (e ≫ Scheme.Modules.projectiveBundleπ
          (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (N ⊞ 𝟙_ Z0.Modules)))
    (h1 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j1))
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
          (pback eZ).map (dm[pr2]) ≫ split =
            (pback eZ).map ((λ_ (SheafOfModules.dual (𝟙_ Z0.Modules))).inv ≫
              (CategoryTheory.ihom.ev (𝟙_ Z0.Modules)).app (𝟙_ Z0.Modules)) ≫
            (Scheme.Modules.pullbackObjUnitIso eZ).hom ≫
            (Scheme.Modules.pullbackObjUnitIso (eZ ≫ fZ)).inv ≫
            (pback (eZ ≫ fZ)).map u ≫ Stack.conormalSquareMap ht))
    (h2 : (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2) ≫ linE =
      ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app _ ≫ (pc (snd T D).left _).inv.app _) ≫
        Scheme.Modules.globalSectionsSmul ((pback (snd T D).left).obj ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj (𝟙_ Z0.Modules)))
          ((fst T D).left.appTop.hom chr[-1]) ≫
        (pback (snd T D).left).map ((pback (e ≫
          Scheme.Modules.projectiveBundleπ (Stack.dualQuasicoherent
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map
          j2)) :
    (pback (ModObj.smul (M := T) (X := D)).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) ≫ linE =
      linB ≫ (pback (snd T D).left).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj e (Stack.schemeTautologicalLine
            (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫
          (pback e).map (Stack.schemeTautologicalIncl
            (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)) ≫ (pc e _).hom.app _) := by
  subst hj
  subst htJ
  exact exceptionalInclusion_equivariant_of_geometry (W := W) (D := D) (N := N)
    ζ β i eZ iD ha hq bl hβ πC sq hx hE m pr1 split hsplit1 e hp hbase e0 incl hincl lw hlw linM
    hlinM iso hrees linA hiso γ0 fZ ψ hψl hψ ht pr2 hN j1 j2 htot linB dB hdB hlinB linE h1
    htime h2

end HodgeAtoms
