module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.constant_z_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
import Mathlib.Algebra.Category.Grp.AB
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.module_pullback_abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.module_pullback_one

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- For a ringed topos morphism, prescribed comparison maps on the constant integer
sheaves and on underlying abelian sheaves that agree on the integer generator give the
commutation of the square on integer sections of the unit modules. -/
@[blueprint "HodgeAtoms.Stack.modulePullback_abelianComparison_with_sections"]
theorem modulePullback_abelianComparison_with_sections
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (e : 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)) ≅
      (modulePullback R S φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))
    (he : (modulePullbackDirectImageAdjunction R S φ).unit.app (𝟙_ _) ≫
      (moduleDirectImage φ).map e.inv = moduleDirectImageLaxMonoidalEpsilon φ) :
    let f := φ.geometric
    let g : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
      ⟨f.R, f.L, f.adj, f.preservesFiniteLimits⟩
    let Z := AddCommGrpCat.of (ULift.{w} ℤ)
    let ZJ := (constantSheaf J AddCommGrpCat.{w}).obj Z
    let ZK := (constantSheaf K AddCommGrpCat.{w}).obj Z
    let G := Stacks.CategoryTheory.Sites.abelianInverseImage g
    let U := SheafOfModules.toSheaf (ringCatSheaf R)
    let V := SheafOfModules.toSheaf (ringCatSheaf S)
    let VK := sheafCompose K (forget AddCommGrpCat.{w})
    let sJ := (constantZGenerator_exists J).choose
    let sK := (constantZGenerator_exists K).choose
    ∀ (t : 𝟙_ (Sheaf K (Type w)) ⟶ g.inverseImage.obj (𝟙_ (Sheaf J (Type w))))
      (k : ZK ⟶ G.obj ZJ)
      (b : U ⋙ G ⟶ modulePullback R S φ ⋙ V),
      sK ≫ VK.map k = t ≫ g.inverseImage.map sJ →
      (∀ M, VK.map (b.app M) = modulePullbackUnitUnderlyingMap φ M) →
      ∀ (a : ZJ ⟶ U.obj (𝟙_ _)) (d : ZK ⟶ V.obj (𝟙_ _)),
        (∀ W, (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv
          ((Functor.const Cᵒᵖ).obj Z) _ a).app W) (ULift.up 1) = (1 : (ringCatSheaf R).obj.obj W)) →
        (∀ W, (((sheafificationAdjunction K AddCommGrpCat.{w}).homEquiv
          ((Functor.const Dᵒᵖ).obj Z) _ d).app W) (ULift.up 1) = (1 : (ringCatSheaf S).obj.obj W)) →
        k ≫ G.map a ≫ b.app (𝟙_ _) = d ≫ V.map e.hom := by
  intro f g Z ZJ ZK G U V VK sJ sK t k b hk hb a d ha hd
  let UK := sheafCompose J (forget AddCommGrpCat.{w})
  let W := V ⋙ VK
  let r : 𝟙_ (Sheaf J (Type w)) ⟶ (U ⋙ UK).obj (𝟙_ _) := ObjectProperty.homMk
    { app := fun V => TypeCat.ofHom fun _ => (1 : (ringCatSheaf R).obj.obj V)
      naturality := fun _ _ f => by ext _; exact (map_one ((ringCatSheaf R).obj.map f).hom).symm }
  let s : 𝟙_ (Sheaf K (Type w)) ⟶ W.obj (𝟙_ _) := ObjectProperty.homMk
    { app := fun V => TypeCat.ofHom fun _ => (1 : (ringCatSheaf S).obj.obj V)
      naturality := fun _ _ f => by ext _; exact (map_one ((ringCatSheaf S).obj.map f).hom).symm }
  have hu := modulePullbackUnitUnderlyingMap_one φ e he t
  let B : Sheaf K AddCommGrpCat.{w} :=
    (modulePullback R S φ ⋙ V).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
  let c := b.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
  let b' : ZK ⟶ B := d ≫ V.map e.hom
  have ha' : sJ ≫ UK.map a = r := by
    ext X p
    exact (((constantZGenerator_exists J).choose_spec (U.obj (𝟙_ _))).2 a X).trans (ha X)
  have hy : ∀ X, (((sheafificationAdjunction K AddCommGrpCat.{w}).homEquiv
      ((Functor.const Dᵒᵖ).obj Z) B b').app X) (ULift.up 1) =
      (s ≫ W.map e.hom).hom.app X PUnit.unit := by
    intro X
    rw [(sheafificationAdjunction K AddCommGrpCat.{w}).homEquiv_naturality_right]
    exact congrArg (fun v => (V.map e.hom).hom.app X v) (hd X)
  have hb' : sK ≫ VK.map b' = s ≫ W.map e.hom := by
    ext X p
    exact (((constantZGenerator_exists K).choose_spec B).2 b' X).trans (hy X)
  apply (((constantZGenerator_exists K).choose_spec B).1).injective
  change sK ≫ VK.map (k ≫ G.map a ≫ c) = sK ≫ VK.map b'
  have hmap : VK.map (G.map a) = g.inverseImage.map (UK.map a) := rfl
  conv_lhs => rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hk, hmap]
  erw [Category.assoc t]
  erw [← Category.assoc (g.inverseImage.map sJ), ← g.inverseImage.map_comp, ha']
  rw [show VK.map c = modulePullbackUnitUnderlyingMap φ (𝟙_ _) from hb (𝟙_ _)]
  exact hu.trans hb'.symm

end HodgeAtoms.Stack
