module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.fibre.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.modification.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.modification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleZero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.schemeStackSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Cones
open scoped AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall

lemma G_phi_zeroMod_app {T : Scheme.{0}} (g : T ⟶ X) :
    (D.G_phi_zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨g⟩⟩ =
      (D.G_phi_zeroPoint g).hom := by
  rfl

def G_zeroMod : S'.quotientAction.zeroSection ≫ D.G_phi ≅ S.quotientAction.zeroSection := by
  exact D.G_phi_zeroMod

lemma F_scaleCommIso_zeroPush (T : Over X) (x : S'.Q.obj ⟨op T⟩) :
    (D.F.app ⟨op T⟩).toFunctor.map ((S'.scaleQZeroIso T).hom.app x) ≫
        (D.zeroPushIso T).hom =
      (D.F_scaleCommIso T 0).hom.app x ≫
        (S.scaleQZeroIso T).hom.app ((D.F.app ⟨op T⟩).toFunctor.obj x) :=
  by
    exact D.F_scaleCommIso_zero T x

lemma G_eqActMod_zero (T : Scheme.{0}) (z : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.quotientAction.zeroIso T).hom.app z) ≫
        (D.G_zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app
          ((S'.Z.toBase.app ⟨op T⟩).toFunctor.obj z) =
      (D.G_eqActMod T 0).hom.app z ≫
        (S.quotientAction.zeroIso T).hom.app ((D.G_phi.app ⟨op T⟩).toFunctor.obj z) ≫
        (S.quotientAction.zeroSection.app ⟨op T⟩).toFunctor.map
          ((D.G_phi_overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
  have glue {C : Type 1} [Category.{0} C] {a b c d e y : C}
      {u : a ⟶ c} {i : a ⟶ b} {f f' : b ⟶ c} {z : c ⟶ y}
      {j : b ⟶ d} {w : d ⟶ y} {v : e ⟶ y} (k : e ≅ d)
      (h : u = i ≫ f) (hf : f = f') (h' : f' ≫ z = j ≫ w) (h'' : v = k.hom ≫ w) :
      u ≫ z = (i ≫ j ≫ k.inv) ≫ v ≫ 𝟙 y := by
    rw [h, hf, Category.assoc, h', h'', Category.comp_id, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]
  obtain ⟨g, x, rfl⟩ := S'.fiber_exists_eq z
  let W := Over.mk g
  let y := (D.F.app ⟨op W⟩).toFunctor.obj x
  have drop {C : Type 1} [Category.{0} C] {a b c : C} {u : a ⟶ c} {v : a ⟶ b} {w : b ⟶ c}
      {p : c = c} (h : u = v ≫ w ≫ eqToHom p) : u = v ≫ w := by simpa using h
  have push {C E : Type 1} [Category.{0} C] [Category.{0} E] (P : C ⥤ E)
      {a b c : C} {u : a ⟶ b} {i : b ⟶ c} {m : a ⟶ c} (h : m = u ≫ i) :
      P.map m = P.map u ≫ P.map i := (congrArg P.map h).trans (P.map_comp _ _)
  have h := push (D.G_phi.app ⟨op T⟩).toFunctor (drop (S'.compareM_zero W x))
  have h' := congrArg (S.fibFunctor W).map (D.F_scaleCommIso_zeroPush W x)
  simp only [Functor.map_comp] at h'
  have hf := (D.G_phi_map_fibFunctor g ((S'.scaleQZeroIso W).hom.app x)).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  have h'' := drop (S.compareM_zero W y)
  have e := glue ((S.compareM W 0).app y) h hf h' h''
  have ho : (D.G_phi_overX.hom.as.app ⟨op T⟩).toNatTrans.app ((S'.fibFunctor W).obj x) =
      𝟙 (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨g⟩⟩) :=
    HodgeAtoms.Stack.schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  rw [D.G_eqActMod_hom_app, ho]
  erw [(S.quotientAction.zeroSection.app ⟨op T⟩).toFunctor.map_id]
  have he : (D.G_zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨g⟩⟩ =
      (D.G_phi_zeroPoint g).hom := D.G_phi_zeroMod_app g
  have hh := congrArg ((D.G_phi.app ⟨op T⟩).toFunctor.map
    ((S'.quotientAction.zeroIso T).hom.app ((S'.fibFunctor W).obj x)) ≫ ·) he
  have step := hh.trans e
  exact step

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
