module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.composite_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_differential
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- A commuting ordinary square with a comparison on pulled differentials
computes the projected derivation along the opposite path. -/
theorem chartDifferential_square
    {M : SheafOfModules.{u+1} (ringCatSheaf R)}
    {N : SheafOfModules.{u+1} (ringCatSheaf R')}
    {A : Sheaf K CommRingCat.{u+1}} (φ : A ⟶ S)
    (b : (modulePullback R S f).obj M ⟶ (sheafDifferentialPair φ).1)
    (c : (modulePullback R R' h).obj M ⟶ N)
    (ψ : (modulePullback S S' g).obj (sheafDifferentialPair φ).1 ⟶ (modulePullback R' S' f').obj N)
    (he : (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
      (modulePullbackCompIso f g).hom.app M ≫ (modulePullback S S' g).map b ≫ ψ =
        (modulePullback R' S' f').map c)
    {V : C} (x : R.obj.obj (op V)) (m : M.val.obj (op V))
    (hb : ∀ (U : D) (p : (f.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U)),
      (b.val.app (op U)).hom (modulePullbackPointValue f M p m) =
        (sheafDifferentialPair φ).2.d (cotangentPulledBackRingSections f.geometric f.structureMap p x)) :
    let α := (ringedInverseImage g.geometric).map φ
    let B := (ringedInverseImage g.geometric).obj S
    let G := (modulePullback R' S' f').obj N
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K' (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf S') ⋙ sheafCompose K' (forget AddCommGrpCat.{u+1})
    ∀ (L : SheafOfModules.{u+1} (ringCatSheaf B))
      (t : (sheafDifferentialPair α).1 ⟶ L) (u₀ : flatB.obj L ⟶ flatC.obj G),
      let w (W : D') (y : B.obj.obj (op W)) :=
        u₀.hom.app (op W) (t.val.app (op W) ((sheafDifferentialPair α).2.d y))
      (∀ (U : D) (W : D')
        (q : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W))
        (y : S.obj.obj (op U)),
        (ψ.val.app (op W)).hom (modulePullbackPointValue g _ q ((sheafDifferentialPair φ).2.d y)) =
          w W (cotangentPulledBackRingSections g.geometric (𝟙 _) q y)) →
      ∀ {U : C'} {W : D'}
        (p : (h.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
        (q : (f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)),
      w W (cotangentPulledBackRingSections f'.geometric
        (RingedToposMorphism.squareBaseRingMap h g f f' (ringedToposIsoSymm e)).1 q
        (cotangentPulledBackRingSections h.geometric (𝟙 _) p x)) =
      modulePullbackPointValue f' N q ((c.val.app (op U)).hom (modulePullbackPointValue h M p m)) := by
  intro α B G flatB flatC L t u₀ w hw U W p q
  let d : (sheafCompose K' (forget CommRingCat.{u+1})).obj B ⟶
      flatB.obj (sheafDifferentialPair α).1 :=
    ⟨{ app := fun Z => TypeCat.ofHom (fun y => (sheafDifferentialPair α).2.d y)
       naturality := fun _ _ j => by
         ext y
         exact (sheafDifferentialPair α).2.d_map j y }⟩
  refine chartComposite_square f f' h g e ((modulePullback S S' g).map b ≫ ψ)
    c he (d ≫ flatB.map t ≫ u₀) x m ?_ p q
  intro Z T s r
  refine (hw Z T r _).symm.trans (congrArg (ψ.val.app (op T)).hom ?_)
  exact (congrArg (modulePullbackPointValue g _ r) (hb Z s).symm).trans
    (modulePullbackPointValue_naturality g b r _).symm
end HodgeAtoms.Stack
