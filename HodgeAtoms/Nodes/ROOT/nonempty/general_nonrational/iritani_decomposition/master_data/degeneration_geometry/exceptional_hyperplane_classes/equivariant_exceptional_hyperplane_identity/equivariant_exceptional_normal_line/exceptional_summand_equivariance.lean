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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.rees_summand_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.time_section_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_equivariance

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

private theorem summandTransport {D Z X : Scheme.{0}} (θ πZ : D ⟶ Z) (hp : θ = πZ)
    (a q : X ⟶ D) (h : a ≫ θ = q ≫ θ) (hθ : a ≫ πZ = q ≫ πZ) {M0 G : Z.Modules}
    (mG : M0 ⟶ G) {M A : D.Modules} (reesQuot : (pback πZ).obj G ⟶ M) (iso : M ≅ A)
    (s : (pback θ).obj G ⟶ A)
    (hs : reesQuot ≫ iso.hom = (Scheme.Modules.pullbackCongr hp.symm).hom.app G ≫ s)
    (linM : (pback a).obj M ⟶ (pback q).obj M) (linA : (pback a).obj A ⟶ (pback q).obj A)
    (hiso : (pback a).map iso.hom ≫ linA = linM ≫ (pback q).map iso.hom)
    (w : Γ(X, ⊤))
    (hr : (pback a).map ((pback πZ).map mG ≫ reesQuot) ≫ linM =
      (((pc a πZ).hom.app M0 ≫ (Scheme.Modules.pullbackCongr hθ).hom.app M0 ≫
        (pc q πZ).inv.app M0) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback πZ).obj M0)) w) ≫
        (pback q).map ((pback πZ).map mG ≫ reesQuot)) :
    (pback a).map ((pback θ).map mG ≫ s) ≫ linA =
      ((pc a θ).hom.app M0 ≫ (Scheme.Modules.pullbackCongr h).hom.app M0 ≫
        (pc q θ).inv.app M0) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback θ).obj M0)) w ≫
        (pback q).map ((pback θ).map mG ≫ s) := by
  subst hp
  have hs' : reesQuot ≫ iso.hom = s := by
    refine hs.trans ((eq_whisker ?_ s).trans (Category.id_comp s))
    simp [Scheme.Modules.pullbackCongr]
  have e : (pback θ).map mG ≫ s = ((pback θ).map mG ≫ reesQuot) ≫ iso.hom := by
    rw [← hs', Category.assoc]
  rw [e]
  refine (eq_whisker ((pback a).map_comp _ iso.hom) linA).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ hiso).trans ((Category.assoc _ _ _).symm.trans ((eq_whisker hr _).trans ?_))))
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (whisker_eq _ (whisker_eq _ ((pback q).map_comp _ _).symm)))

/-- The first summand of the dualized tautological inclusion, coming from the conormal sheaf of
the centre, is equivariant on the exceptional divisor. -/
theorem exceptionalSummandN_equivariant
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
      linM ≫ (pback (snd T D).left).map iso.hom) :
    (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr1] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫ linA.hom =
    ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app (SheafOfModules.dual N) ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app (SheafOfModules.dual N) ≫
      (pc (snd T D).left _).inv.app (SheafOfModules.dual N)) ≫
      (pback (snd T D).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr1] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) := by
  have hθ : (ModObj.smul (M := T) (X := D)).left ≫ (πC ≫ eZ) = (snd T D).left ≫ (πC ≫ eZ) := by
    rw [← hp]
    exact hbase
  have hjF : (T ◁ iD).left ≫ (fst T W).left = (fst T D).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst T iD)
  have hW : IsPullback (fst T W).left (snd T W).left (T).hom W.hom :=
    IsPullback.of_hasPullback (T).hom W.hom
  have hD : IsPullback (fst T D).left (snd T D).left (T).hom D.hom :=
    IsPullback.of_hasPullback (T).hom D.hom
  have sq' : IsPullback (T ◁ iD).left (snd T D).left (snd T W).left iD.left := by
    refine IsPullback.of_right (h₁₂ := (fst T W).left) (h₂₂ := W.hom) (v₁₃ := (T).hom) ?_
      hq.symm hW
    rw [hjF, Over.w iD]
    exact hD
  haveI : IsClosedImmersion (T ◁ iD).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq'.flip inferInstance
  haveI : Flat (snd T W).left :=
    MorphismProperty.of_isPullback (P := @Flat) hW (inferInstance : Flat (T).hom)
  have hk := conormalSquareMap_linearization ha.symm hq.symm e0 incl hincl lw hlw linM hlinM
  have hr1 := reesSummand_equivariant ha.symm sq' sq split e0 linM hk (β := β) (ζ := ζ) hx hθ hβ
    m _ hsplit1 _ rfl
  have hsN := summandTransport _ _ hp _ _ hbase hθ _ _ iso _ hrees linM linA.hom hiso 1
    (hr1.trans (eq_whisker ((Category.comp_id _).symm.trans
      (whisker_eq _ (Scheme.Modules.globalSectionsSmul_one _).symm)) _))
  rw [Scheme.Modules.globalSectionsSmul_one] at hsN
  exact hsN

/-- The second summand of the dualized tautological inclusion, coming from the time coordinate,
is equivariant on the exceptional divisor up to the weight of that coordinate. -/
theorem exceptionalSummandO_equivariant
    {Z0 X0 Yp I0 : Scheme.{0}}
    (ζ : Z0 ⟶ X0)
    [IsClosedImmersion ζ]
    (β : Yp ⟶ X0)
    (γ0 : Yp ⟶ (P1).left)
    (fZ : Z0 ⟶ S)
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
    (ψ : W ⟶ P1)
    (hψl : ψ.left = bl ≫ γ0)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left)
    (hβ : (ModObj.smul (M := T) (X := W)).left ≫ (bl ≫ β) = (snd T W).left ≫ (bl ≫ β))
    (πC : D.left ⟶ I0)
    (sq : IsPullback iD.left πC bl i)
    (hx : i ≫ β = eZ ≫ ζ)
    (ht : i ≫ γ0 = (eZ ≫ fZ) ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
    {N : Z0.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree Z0 (N ⊞ 𝟙_ Z0.Modules))
    (m : ζ.conormal.obj ≅ SheafOfModules.dual N)
    (pr2 : (N ⊞ 𝟙_ Z0.Modules : Z0.Modules) ⟶ 𝟙_ Z0.Modules)
    (split : (pback eZ).obj (SheafOfModules.dual
        (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ⟶
      i.conormal.obj)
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
      linM ≫ (pback (snd T D).left).map iso.hom) :
    (pback (ModObj.smul (M := T) (X := D)).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr2] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) ≫ linA.hom =
    ((pc (ModObj.smul (M := T) (X := D)).left _).hom.app (SheafOfModules.dual (𝟙_ Z0.Modules)) ≫
      (Scheme.Modules.pullbackCongr hbase).hom.app (SheafOfModules.dual (𝟙_ Z0.Modules)) ≫
      (pc (snd T D).left _).inv.app (SheafOfModules.dual (𝟙_ Z0.Modules))) ≫
      Scheme.Modules.globalSectionsSmul ((pback (snd T D).left).obj ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).obj
          (SheafOfModules.dual (𝟙_ Z0.Modules)))) ((fst T D).left.appTop.hom chr[1]) ≫
      (pback (snd T D).left).map ((pback (e ≫ Scheme.Modules.projectiveBundleπ
      (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).map dm[pr2] ≫
      ((pc e (Scheme.Modules.projectiveBundleπ
        (Stack.dualQuasicoherent (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)).obj)).inv.app
        (SheafOfModules.dual (N ⊞ 𝟙_ Z0.Modules : Z0.Modules)) ≫
      (pback e).map (Stack.schemeDegreeOneQuotient (⟨_, hE⟩ : FiniteLocallyFreeSheaf Z0)))) := by
  have hθ : (ModObj.smul (M := T) (X := D)).left ≫ (πC ≫ eZ) = (snd T D).left ≫ (πC ≫ eZ) := by
    rw [← hp]
    exact hbase
  have hjF : (T ◁ iD).left ≫ (fst T W).left = (fst T D).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst T iD)
  have hW : IsPullback (fst T W).left (snd T W).left (T).hom W.hom :=
    IsPullback.of_hasPullback (T).hom W.hom
  have hD : IsPullback (fst T D).left (snd T D).left (T).hom D.hom :=
    IsPullback.of_hasPullback (T).hom D.hom
  have sq' : IsPullback (T ◁ iD).left (snd T D).left (snd T W).left iD.left := by
    refine IsPullback.of_right (h₁₂ := (fst T W).left) (h₂₂ := W.hom) (v₁₃ := (T).hom) ?_
      hq.symm hW
    rw [hjF, Over.w iD]
    exact hD
  haveI : IsClosedImmersion (T ◁ iD).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq'.flip inferInstance
  haveI : Flat (snd T W).left :=
    MorphismProperty.of_isPullback (P := @Flat) hW (inferInstance : Flat (T).hom)
  have hk := conormalSquareMap_linearization ha.symm hq.symm e0 incl hincl lw hlw linM hlinM
  obtain ⟨hzcl, u, g, hz, husplit, hg, hv⟩ := timeClass_data _ htime
  letI := hzcl
  have hs : (ModObj.smul (M := T) (X := D)).left ≫ (πC ≫ eZ ≫ fZ) =
      (snd T D).left ≫ (πC ≫ eZ ≫ fZ) := by
    have h := congrArg (· ≫ fZ) hθ
    simpa only [Category.assoc] using h
  have hweight := timeSection_weight ψ hψ
  rw [hψl] at hweight
  obtain ⟨hle, hw⟩ := hweight
  rw [← hg] at hw
  have hr2 := reesTimeSummand_equivariant ha.symm sq' sq split e0 linM hk ht _ _ u husplit hθ hs
    _ g hz hv _ hle hw _ rfl
  have hwD : (T ◁ iD).left.appTop.hom ((fst T W).left.appTop.hom chr[1]) =
      (fst T D).left.appTop.hom chr[1] := by
    rw [← hjF]
    rfl
  rw [hwD] at hr2
  exact summandTransport _ _ hp _ _ hbase hθ _ _ iso _ hrees linM linA.hom hiso _ hr2

end HodgeAtoms
