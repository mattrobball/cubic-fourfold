module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.canonical_special_fibre
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.zero_chart
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

/-!
# Charts of a deformation space and of its zero fibre

An étale chart of the ambient stack, with the base change of the centre given by a terminal arrow of test
points, gives charts of the deformation space and of its zero fibre by the deformation to the normal cone
and the normal cone, compatibly.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism to the stack of a scheme gives a morphism of schemes on each test point, compatibly with
arrows, with composition and with 2-isomorphisms. -/
theorem exists_parameter_points {X : StackInGroupoids.{u}} {A : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack A)) :
    ∃ par : ∀ d : X.toSchPseudofunctor.CoGrothendieck, d.base ⟶ A,
      (∀ {d d' : X.toSchPseudofunctor.CoGrothendieck} (g : d ⟶ d'), g.base ≫ par d' = par d) ∧
      (∀ {P : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack P) X) (q : P ⟶ A),
        a.vcomp f = schemeStackMap q → par (schemePointObject a) = q) ∧
      ∀ {Y : StackInGroupoids.{u}} {B : Scheme.{u}} (ι : StackInGroupoids.Hom Y X)
        (g : StackInGroupoids.Hom Y (schemeStack B)) (z : B ⟶ A),
        Nonempty (@Iso (Y.toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (g.vcomp (schemeStackMap z)) (ι.vcomp f)) →
        ∀ y : Y.toSchPseudofunctor.CoGrothendieck, ∃ k : y.base ⟶ B,
          par ((Pseudofunctor.CoGrothendieck.map ι).obj y) = k ≫ z := by
  let val : ∀ {V : Scheme.{u}}, (schemeStack A).toSchPseudofunctor.obj ⟨op V⟩ → (V ⟶ A) :=
    fun {V} x => (show ULift.{u + 1} (Discrete (V ⟶ A)) from x).down.as
  refine ⟨fun d => val ((Pseudofunctor.CoGrothendieck.map f).obj d).fiber, ?_, ?_, ?_⟩
  · intro d d' g
    exact schemeStack_arrow_base ((Pseudofunctor.CoGrothendieck.map f).map g)
  · intro P a q h
    have h₁ : ((a.vcomp f).app ⟨op P⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩) =
        ((schemeStackMap q).app ⟨op P⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩) :=
      congrArg (fun k : StackInGroupoids.Hom (schemeStack P) (schemeStack A) =>
        (k.app ⟨op P⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) h
    exact (congrArg val h₁).trans (Category.id_comp q)
  · rintro Y B ι g z ⟨e⟩ y
    have h : g.vcomp (schemeStackMap z) = ι.vcomp f := hom_schemeStack_eq_of_iso e
    refine ⟨(show ULift.{u + 1} (Discrete (y.base ⟶ B)) from
      (g.app ⟨op y.base⟩).toFunctor.obj y.fiber).down.as, ?_⟩
    exact congrArg (fun k : StackInGroupoids.Hom Y (schemeStack A) =>
      val ((k.app ⟨op y.base⟩).toFunctor.obj y.fiber)) h.symm

/-- **Charts of the deformation space.** Let `D` be a deformation of the closed immersion `w : W ⟶ Z`, let
`t : T ⟶ Z` be étale and let `j : U ⟶ W` with an arrow over `U ⟶ T` which is terminal among the arrows from
images of objects of `W` to the object of `t`. Then the deformation to the normal cone of `U ⟶ T` and the
normal cone are charts of `D` and of its zero fibre, compatibly with the parameter and the canonical
inclusion of the normal cone. -/
theorem StackDeformationSpace.exists_chart_data {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) {T U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Z.X) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (a : (Pseudofunctor.CoGrothendieck.map w.left).obj (schemePointObject j) ⟶ schemePointObject t)
    [AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from a.base)]
    (ha : Nonempty (IsTerminal (CostructuredArrow.mk a))) :
    ∃ (s : (Over.mk (Scheme.Hom.normalConeToBase (show U ⟶ T from a.base))).left ⟶
        (Scheme.IdealSheafData.deformationSpace (Scheme.Hom.ker (show U ⟶ T from a.base))).left)
      (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show U ⟶ T from a.base))).left) D.total.X)
      (cB : StackInGroupoids.Hom (schemeStack (Over.mk (Scheme.Hom.normalConeToBase
        (show U ⟶ T from a.base))).left) (D.zero.toStackOver D.total).X),
      IsCanonicalDeformationSpecialFibre (show U ⟶ T from a.base) s ∧
      IsPullback s (Scheme.Hom.normalConeToBase (show U ⟶ T from a.base) ≫ (show U ⟶ T from a.base))
        (Scheme.IdealSheafData.deformationSpace (Scheme.Hom.ker (show U ⟶ T from a.base))).hom
        (AffineSpace.homOfVector (𝟙 T) fun _ => 0) ∧
      IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show U ⟶ T from a.base))).hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)))
        D.projection.left t ∧
      dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show U ⟶ T from a.base))).hom ≫ AffineSpace.map PUnit.{u + 1}
          (show T ⟶ B from Z.str ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) ∧
      IsTwoCartesian cB (schemeStackMap (Over.mk (Scheme.Hom.normalConeToBase
        (show U ⟶ T from a.base))).hom) D.zeroProjection.left j ∧
      Nonempty (@Iso ((schemeStack (Over.mk (Scheme.Hom.normalConeToBase
          (show U ⟶ T from a.base))).left).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
        ((schemeStackMap s).vcomp dB)) := by
  have sq := isTwoCartesian_of_terminal_arrow D.centreClosed t j a ha
  obtain ⟨b, hb, -⟩ := schemeStackHom_representation (t.vcomp Z.toBase)
  have hbs : b = (show T ⟶ B from Z.str ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) := by
    have h₁ := congrArg (fun k : StackInGroupoids.Hom (schemeStack T) (schemeStack B) =>
      (show ULift.{u + 1} (Discrete (T ⟶ B)) from (k.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as) hb
    exact ((Category.id_comp b).symm.trans h₁.symm :)
  subst hbs
  obtain ⟨dB, h₁, h₂⟩ := D.chart (Over.mk _) (Over.homMk t hb) ht U (show U ⟶ T from a.base) j sq
  obtain ⟨s, hs, hsp⟩ := exists_isCanonicalDeformationSpecialFibre (show U ⟶ T from a.base)
  obtain ⟨cB, hi, hcB⟩ := D.exists_zero_chart _ sq h₁ h₂ hsp
  exact ⟨s, dB, cB, hs, hsp, h₁, h₂, hcB, hi⟩

/-- A morphism of charts, commuting with the maps to stacks up to a 2-isomorphism, gives an arrow between
the objects of the charts whose base is the morphism. -/
theorem exists_schemePointObject_arrow {C E : Scheme.{u}} {D₀ D : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom (schemeStack C) D₀) (ι : StackInGroupoids.Hom D₀ D) (s : C ⟶ E)
    (d : StackInGroupoids.Hom (schemeStack E) D)
    (e : Nonempty (@Iso ((schemeStack C).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp ι) ((schemeStackMap s).vcomp d))) :
    ∃ δ : (Pseudofunctor.CoGrothendieck.map ι).obj (schemePointObject c) ⟶ schemePointObject d,
      δ.base = s := by
  obtain ⟨e⟩ := e
  obtain ⟨N, hN⟩ := exists_iso_map_comp c ι (schemeStackMap s) d e
  let pC : (schemeStack C).toSchPseudofunctor.CoGrothendieck :=
    ⟨C, show ULift.{u + 1} (Discrete (C ⟶ C)) from ⟨⟨𝟙 C⟩⟩⟩
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow (𝟙 C ≫ s) (𝟙 E) s
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨N.hom.app pC ≫ (Pseudofunctor.CoGrothendieck.map d).map k, ?_⟩
  have h₁ : (N.hom.app pC).base = 𝟙 C := congrArg (fun f => f.base) (hN pC)
  exact (congrArg₂ (· ≫ ·) h₁ hk).trans (Category.id_comp s)

end HodgeAtoms.Stack
