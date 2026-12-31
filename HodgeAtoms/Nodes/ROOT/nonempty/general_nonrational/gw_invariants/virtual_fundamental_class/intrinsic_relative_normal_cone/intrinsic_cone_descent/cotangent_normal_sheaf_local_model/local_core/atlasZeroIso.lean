module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasData
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal
variable {S U V : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {h : U ⟶ S} {q : V ⟶ U}

variable {Y : StackInGroupoids.{0}}
    {p : Y.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}


variable
    {A : PointedContractingA1Action (schemeStack U) Y p (schemeStackMap h)}
    {B : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap h)}
    {φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Scheme.{0}}
    {v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      P.obj x ⟶ P.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩}
    {σ : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, x.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map φ).obj x)}

set_option backward.isDefEq.respectTransparency false
variable
    (hnat : ∀ {x y : Y.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y), σ x ≫ P.map ((Pseudofunctor.CoGrothendieck.map φ).map k) =
    k.base ≫ σ y)
    (hext : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) {y : Z.toSchPseudofunctor.CoGrothendieck} (f g : (Pseudofunctor.CoGrothendieck.map φ).obj x ⟶ y),
    σ x ≫ P.map f = σ x ≫ P.map g → f = g)
    (hlift : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
    ∃ f : (φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
        (B.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x),
      σ ⟨T, (A.m T s).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map f) =
        σ ⟨T, x⟩ ≫ v ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩ s)
    (hscale : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
    P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow B k s))
    (hone : ∀ x, v x 1 = P.map ((ι Z.toSchPseudofunctor x.base).map ((B.unitIso x.base).hom.app x.fiber)))
    (hmul : ∀ x s t, v x (s * t) ≫ P.map ((ι Z.toSchPseudofunctor x.base).map
      ((B.assocIso x.base s t).hom.app x.fiber)) =
    v x t ≫ v ⟨x.base, (B.m x.base t).obj x.fiber⟩ s)
    (hzero : ∃ w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck, b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b),
    ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
variable (α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ (φ.app ⟨op T⟩).toFunctor ≅ (φ.app ⟨op T⟩).toFunctor ⋙ B.m T s)
    (ha : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
      σ ⟨T, (A.m T s).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map ((α T s).hom.app x)) =
        σ ⟨T, x⟩ ≫ v ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩ s)



include hnat hext in
theorem scalarAtlas_isoOfMark
    (a : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (b : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (w : ∀ x : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map b).obj x))
    (hw : ∀ {x y : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y),
      w x ≫ P.map ((Pseudofunctor.CoGrothendieck.map b).map k) = k.base ≫ w y)
    (lift : ∀ (T : Scheme.{0}) (x : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ∃ d : ((a ≫ φ).app ⟨op T⟩).toFunctor.obj x ⟶ (b.app ⟨op T⟩).toFunctor.obj x,
        σ ⟨T,(a.app ⟨op T⟩).toFunctor.obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map d) = w ⟨T,x⟩) :
    ∃ δ : a ≫ φ ≅ b, ∀ (T : Scheme.{0}) (x : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      σ ⟨T,(a.app ⟨op T⟩).toFunctor.obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map
        ((δ.hom.as.app ⟨op T⟩).toNatTrans.app x)) = w ⟨T,x⟩ := by
  choose d hd using lift
  let L := Pseudofunctor.CoGrothendieck.map a
  let F := Pseudofunctor.CoGrothendieck.map (a ≫ φ)
  let G := Pseudofunctor.CoGrothendieck.map b
  let e (x : (schemeStack U).toSchPseudofunctor.CoGrothendieck) : F.obj x ≅ G.obj x :=
    (ι Z.toSchPseudofunctor x.base).mapIso
      (@asIso _ _ _ _ (d x.base x.fiber) ((Z.isGroupoid x.base).all_isIso _))
  have h (x) : σ (L.obj x) ≫ P.map (e x).hom = w x := hd x.base x.fiber
  have hn {x y} (k : x ⟶ y) : F.map k ≫ (e y).hom = (e x).hom ≫ G.map k := by
    apply hext (L.obj x)
    have h1 : σ (L.obj x) ≫ P.map (F.map k) = k.base ≫ σ (L.obj y) := by
      dsimp only [F]
      rw [coGrothendieckMap_comp_map]
      exact hnat (L.map k)
    rw [P.map_comp, P.map_comp]
    erw [← Category.assoc, h1, Category.assoc, h, ← Category.assoc, h, hw k]
  let i : F ≅ G := NatIso.ofComponents e (fun k => hn k)
  obtain ⟨δ, hδ⟩ := exists_strongTransIso_of_total (a ≫ φ) b i (fun _ => rfl)
  refine ⟨δ, fun T x => ?_⟩
  rw [hδ]
  exact hd T x

end HodgeAtoms.Stack.CotangentLocal
