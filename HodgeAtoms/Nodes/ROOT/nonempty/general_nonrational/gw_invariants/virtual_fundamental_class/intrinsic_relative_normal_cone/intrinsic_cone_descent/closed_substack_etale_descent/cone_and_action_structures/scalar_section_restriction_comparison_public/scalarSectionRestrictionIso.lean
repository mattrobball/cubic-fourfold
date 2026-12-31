module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor

/-- The isomorphism on points underlying the scalar-section restriction comparison. -/
def scalarSectionRestrictionObj {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest πZ πX T' (f.appTop s)).obj z ≅
      (scalarSectionOnTest πZ πX T s ⋙
        ((actionDomain X Z πZ πX).map f.op.toLoc).toFunctor).obj z := by
  let leftObj :=
        ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
          scalarSectionOnTest πZ πX T' (f.appTop s)).obj z
  let rightObj :=
        (scalarSectionOnTest πZ πX T s ⋙
          ((actionDomain X Z πZ πX).map f.op.toLoc).toFunctor).obj z
  let lineIso : leftObj.fst.fst ≅ rightObj.fst.fst := eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    change AffineSpace.homOfVector
          (((πX.app ⟨op T'⟩).toFunctor.obj
            ((πZ.app ⟨op T'⟩).toFunctor.obj
              ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))).down.as)
          (fun _ : PUnit.{u + 1} => f.appTop s) =
        f ≫ AffineSpace.homOfVector
          (((πX.app ⟨op T⟩).toFunctor.obj
            ((πZ.app ⟨op T⟩).toFunctor.obj z)).down.as)
          (fun _ : PUnit.{u + 1} => s)
    rw [AffineSpace.comp_homOfVector]
    have hπZ := (πZ.naturality f.op.toLoc).hom.toNatTrans.app z
    have hπX := (πX.naturality f.op.toLoc).hom.toNatTrans.app
        ((πZ.app ⟨op T⟩).toFunctor.obj z)
    exact congrArg
        (fun g => AffineSpace.homOfVector g (fun _ : PUnit.{u + 1} => f.appTop s))
        ((Discrete.eq_of_hom ((πX.app ⟨op T'⟩).toFunctor.map hπZ)).trans
          (Discrete.eq_of_hom hπX)))
  let eZ : leftObj.fst.snd ≅ rightObj.fst.snd :=
    (Cat.Hom.toNatIso (πZ.naturality f.op.toLoc)).app z
  let a1Iso : leftObj.fst ≅ rightObj.fst := CategoricalPullback.mkIso lineIso eZ (by
    exact Discrete.hom_eq (X := _) (Y := _))
  exact CategoricalPullback.mkIso a1Iso (Iso.refl _) (by
    have hMap := HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom.{u, u + 1}
        (f := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX)
        (g := πZ) f.op ((scalarSectionOnTest πZ πX T s).obj z)
    have hProj :
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX).app ⟨op T'⟩).toFunctor.map
              a1Iso.hom = eZ.hom := rfl
    have hNat :
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX).naturality
              f.op.toLoc).hom.toNatTrans.app
                ((scalarSectionOnTest πZ πX T s).obj z).fst = 𝟙 _ := rfl
    have hObj : ((scalarSectionOnTest πZ πX T s).obj z).iso.hom = 𝟙 _ := rfl
    have hSource :
          (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
            scalarSectionOnTest πZ πX T' (f.appTop s)).obj z).iso.hom = 𝟙 _ := rfl
    have hRight :
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ).map
              f.op.toLoc).toFunctor.obj ((scalarSectionOnTest πZ πX T s).obj z)).iso.hom =
            eZ.inv := by
        rw [hMap, hNat, hObj]
        have hXid := (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map_id
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX).app ⟨op T⟩).toFunctor.obj
              ((scalarSectionOnTest πZ πX T s).obj z).fst)
        erw [hXid]
        erw [Category.id_comp, Category.id_comp]
        rfl
    change
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX).app ⟨op T'⟩).toFunctor.map
            a1Iso.hom ≫
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) πX) πZ).map
              f.op.toLoc).toFunctor.obj ((scalarSectionOnTest πZ πX T s).obj z)).iso.hom =
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
            scalarSectionOnTest πZ πX T' (f.appTop s)).obj z).iso.hom ≫
          (πZ.app ⟨op T'⟩).toFunctor.map
            (Iso.refl (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
              scalarSectionOnTest πZ πX T' (f.appTop s)).obj z).snd).hom
    rw [hProj, hRight, hSource]
    have hπId := (πZ.app ⟨op T'⟩).toFunctor.map_id leftObj.snd
    erw [hπId]
    erw [Category.id_comp]
    exact eZ.hom_inv_id)

/-- Naturality of the scalar-section restriction comparison components. -/
theorem scalarSectionRestrictionIso_naturality {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    {z₁ z₂ : Z.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂) :
    (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
      scalarSectionOnTest πZ πX T' (f.appTop s)).map u) ≫
        (scalarSectionRestrictionObj X Z πZ πX f s z₂).hom =
      (scalarSectionRestrictionObj X Z πZ πX f s z₁).hom ≫
        ((scalarSectionOnTest πZ πX T s ⋙
          ((actionDomain X Z πZ πX).map f.op.toLoc).toFunctor).map u) := by
  apply CategoricalPullback.hom_ext
  · apply CategoricalPullback.hom_ext
    · exact Discrete.hom_eq (X := _) (Y := _)
    · exact (πZ.naturality f.op.toLoc).hom.toNatTrans.naturality u
  · have hL :
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
          scalarSectionOnTest πZ πX T' (f.appTop s)).map u ≫
          (scalarSectionRestrictionObj X Z πZ πX f s z₂).hom).snd =
            (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map u :=
      (CategoricalPullback.comp_snd _ _).trans
        ((Category.comp_id _).trans (by rfl))
    have hR :
        ((scalarSectionRestrictionObj X Z πZ πX f s z₁).hom ≫
          (scalarSectionOnTest πZ πX T s ⋙
            ((actionDomain X Z πZ πX).map f.op.toLoc).toFunctor).map u).snd =
            (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map u :=
      (CategoricalPullback.comp_snd _ _).trans
        ((Category.id_comp _).trans (by rfl))
    exact hL.trans hR.symm

/-- The scalar-section restriction comparison as data, assembled from the pointwise
isomorphisms `scalarSectionRestrictionObj` using their naturality
`scalarSectionRestrictionIso_naturality`: restricting a point and then inserting the
restricted scalar agrees with inserting the scalar and then restricting. -/
def scalarSectionRestrictionIso {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S)) :
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      restriction(Z.toSchPseudofunctor, f) ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
        scalarSectionOnTest πZ πX T s ⋙ restriction(actionDomain X Z πZ πX, f) :=
  fun {_T _T'} f s => NatIso.ofComponents (scalarSectionRestrictionObj X Z πZ πX f s)
    (scalarSectionRestrictionIso_naturality X Z πZ πX f s)

/-- The `Z`-coordinate of the scalar-section restriction comparison is the identity at
every point. -/
theorem scalarSectionRestrictionIso_hom_snd {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    ((scalarSectionRestrictionIso X Z πZ πX f s).hom.app z).snd = 𝟙 _ := rfl


end HodgeAtoms.Cones
