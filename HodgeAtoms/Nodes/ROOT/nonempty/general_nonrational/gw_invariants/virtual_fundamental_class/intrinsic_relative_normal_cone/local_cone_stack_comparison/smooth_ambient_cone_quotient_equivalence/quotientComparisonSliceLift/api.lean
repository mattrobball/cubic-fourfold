module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.total_map_naturality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] ConeQuotientSetup.Q_locallySmall

set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

lemma gMap_isHomLift {R R' : Scheme.{0}} (h : R ⟶ R')
    {x y : S'.Q₀.CoGrothendieck} (φ : x ⟶ y) [Functor.IsHomLift (totalProj S'.Q₀) h φ] :
    Functor.IsHomLift (totalProj S.Q₀) h ((Pseudofunctor.CoGrothendieck.map D.F₀).map φ) :=
  sliceMap_isHomLift D.F₀ h φ

/-- Fibre functor of `G_phi` over a scheme `T`. -/
def G_phiFib (T : Scheme.{0}) : (totalProj S'.Q₀).Fiber T ⥤ (totalProj S.Q₀).Fiber T :=
  sliceMapFib D.F₀ T

def G_phiPsi {T' T : Scheme.{0}} (h : T' ⟶ T) (a : (totalProj S'.Q₀).Fiber T) :
    (D.G_phiFib T').obj ((SliceExtension.pull h).obj a) ⟶
      (SliceExtension.pull h).obj ((D.G_phiFib T).obj a) :=
  sliceMapPsi D.F₀ h a

lemma G_phiPsi_fac {T' T : Scheme.{0}} (h : T' ⟶ T) (a : (totalProj S'.Q₀).Fiber T) :
    (D.G_phiPsi h a).1 ≫ sCart[S.Q₀, h, (D.G_phiFib T).obj a] =
      eqToHom (by rfl) ≫ (Pseudofunctor.CoGrothendieck.map D.F₀).map sCart[S'.Q₀, h, a] ≫
        eqToHom (by rfl) := by
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact @HasFibers.inducedMap_comp Scheme.{0} S.Q₀.CoGrothendieck _ _ (totalProj S.Q₀)
    (HasFibers.canonical (totalProj S.Q₀)) T' T
    ((D.G_phiFib T).obj a).1 ((D.G_phiFib T').obj ((SliceExtension.pull h).obj a))
    ((SliceExtension.pull h).obj ((D.G_phiFib T).obj a)) h
    sCart[S.Q₀, h, (D.G_phiFib T).obj a]
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj S.Q₀) h
      sCart[S.Q₀, h, (D.G_phiFib T).obj a])
    ((Pseudofunctor.CoGrothendieck.map D.F₀).map sCart[S'.Q₀, h, a])
    (D.gMap_isHomLift h sCart[S'.Q₀, h, a])

/-- On `SliceExtension.mk g x`, `G_phiPsi` agrees with `D.F.naturality`. -/
lemma G_phiPsi_mk {T' T : Scheme.{0}} (h : T' ⟶ T) (g : T ⟶ X) (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    D.G_phiPsi h ((S'.fibFunctor (Over.mk g)).obj x) =
      eqToHom (by rfl) ≫ (S.fibFunctor (Over.mk (h ≫ g))).map
        ((D.F.naturality (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom (by rfl) := by
  obtain ⟨p, q, e⟩ := sliceExtensionMap_naturality_inclFibre D.F₀
    (Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)
    ((ShrinkHoms.functor.{0} (S'.Q.obj ⟨op (Over.mk g)⟩)).obj x)
  exact e

/-- Extend the shrunk transformation to stacks over schemes. -/
def G_phi : S'.Z.X.toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor :=
  (StackOver.ofSliceMap S'.Q₀_isGroupoid S.Q₀_isGroupoid S'.Q₀_isStack S.Q₀_isStack D.F₀).left

theorem G_phi_isEquivalence (T : Scheme.{0}) :
    ((D.G_phi.app ⟨op T⟩).toFunctor).IsEquivalence :=
  (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
    (StackOver.ofSliceMap_isFiberwiseEquiv S'.Q₀_isGroupoid S.Q₀_isGroupoid
      S'.Q₀_isStack S.Q₀_isStack D.F₀ D.F₀_isEquivalence) T

/-- The extension preserves the structure map to X. -/
def G_phi_overX : D.G_phi ≫ S.Z.toBase ≅ S'.Z.toBase :=
  eqToIso (Over.w (StackOver.ofSliceMap S'.Q₀_isGroupoid S.Q₀_isGroupoid
    S'.Q₀_isStack S.Q₀_isStack D.F₀))

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
