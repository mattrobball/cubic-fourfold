module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.module_inverse_image_abelian

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- On underlying abelian sheaves the comparison from geometric inverse image to
module pullback is induced by the unit of extension of scalars. -/
@[blueprint "HodgeAtoms.Stack.modulePullback_abelianComparison"]
theorem modulePullback_abelianComparison
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    let f := φ.geometric
    let g : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
      ⟨f.R, f.L, f.adj, f.preservesFiniteLimits⟩
    let L := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      Stacks.CategoryTheory.Sites.abelianInverseImage g
    ∃ b : L ⟶ modulePullback R S φ ⋙ SheafOfModules.toSheaf (ringCatSheaf S),
      ∀ M, (sheafCompose K (forget AddCommGrpCat.{w})).map (b.app M) =
        modulePullbackUnitUnderlyingMap φ M := by
  intro f g L
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
  let := (SheafOfModules.PullbackConstruction.adjunction.{w}
    (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  let U := SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R))
  let η := (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit
  obtain ⟨e, he⟩ := moduleInverseImage_abelianComparison f R
  let b := Functor.whiskerLeft (moduleInverseImage f R) (Functor.whiskerRight η U)
  refine ⟨e.hom ≫ b, ?_⟩
  intro M
  let V := sheafCompose K (forget AddCommGrpCat.{w})
  refine (V.map_comp (e.hom.app M) (b.app M)).trans ?_
  refine (congrArg (fun a => a ≫ V.map (b.app M)) (he M)).trans ?_
  refine (Category.id_comp (V.map (b.app M))).trans ?_
  exact (modulePullbackUnitUnderlyingMap_apply φ M).symm

end HodgeAtoms.Stack
