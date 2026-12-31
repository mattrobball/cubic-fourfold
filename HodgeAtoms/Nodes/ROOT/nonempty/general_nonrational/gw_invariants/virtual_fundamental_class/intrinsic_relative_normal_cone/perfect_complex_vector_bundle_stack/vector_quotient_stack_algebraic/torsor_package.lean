module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_torsor_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers

/-!
# Torsors under sections of a vector bundle and torsors under its total space

For a map `δ : F₀ ⟶ F₁` of vector bundles on `S`, sections of `F₀` and `F₁` over the big site are
the points of their total spaces. So the general comparison of sheaf torsors with geometric torsors
applies to the quotient of the sheaves of sections and the quotient of the total spaces.
-/

universe w u₂ v₂ u₁ v₁ u

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

section Points

variable {S : Scheme.{u}} {F₀ F₁ : FiniteLocallyFreeSheaf S} (δ : F₀ ⟶ F₁)

/-- A product of points of the translation group is the sum of the corresponding sections. -/
theorem totalSpaceHomEquiv_translation_mul (T : Over S)
    (g h : T ⟶ (vectorBundleTranslationAction δ).1.X) :
    totalSpaceHomEquiv F₀ T (letI := (vectorBundleTranslationAction δ).1.grp; g * h) =
      totalSpaceHomEquiv F₀ T g + totalSpaceHomEquiv F₀ T h :=
  totalSpaceHomEquiv_lift_comp_add F₀ g h

/-- The translate of a point is the sum of the corresponding sections. -/
theorem totalSpaceHomEquiv_translation_smul (T : Over S)
    (g : T ⟶ (vectorBundleTranslationAction δ).1.X)
    (v : T ⟶ (vectorBundleTranslationAction δ).2.X) :
    totalSpaceHomEquiv F₁ T (letI := (vectorBundleTranslationAction δ).1.grp
      letI := (vectorBundleTranslationAction δ).2.mod; g • v) =
      totalSpaceHomEquiv F₀ T g ≫ (Scheme.Modules.pullback T.hom).map δ.hom +
        totalSpaceHomEquiv F₁ T v := by
  refine Eq.trans ?_ (congrArg (· + totalSpaceHomEquiv F₁ T v)
    (totalSpaceHomEquiv_comp_map δ T g))
  refine Eq.trans ?_ (totalSpaceHomEquiv_lift_comp_add F₁ _ _)
  exact congrArg (totalSpaceHomEquiv F₁ T) (lift_whiskerRight_assoc g v _ _)

end Points

section Model

variable {S : Scheme.{u}} {X : Type u₁} [Category.{v₁} X] {J : GrothendieckTopology X}
  (H : X ⥤ Over S) {A B : Sheaf J AddCommGrpCat.{u}} (d : A ⟶ B)
  {F₀ F₁ : FiniteLocallyFreeSheaf S} (δ : F₀ ⟶ F₁)

/-- Sections of vector bundles are a translation model of the map they induce, for the action of
the total space of the source on the total space of the target. -/
noncomputable def vectorTranslationModel
    (e₀ : A.obj ⋙ forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₀)
    (e₁ : B.obj ⋙ forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₁)
    (hd : Functor.whiskerRight d.hom (forget AddCommGrpCat) ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft H.op ((pullbackSectionsPresheaf S).map δ))
    (h₀ : ∀ (U : X) (x y : A.obj.obj (op U)),
      let s (a : A.obj.obj (op U)) : 𝟙_ (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₀.obj := e₀.hom.app (op U) a
      s (x + y) = s x + s y)
    (h₁ : ∀ (U : X) (x y : B.obj.obj (op U)),
      let s (a : B.obj.obj (op U)) : 𝟙_ (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₁.obj := e₁.hom.app (op U) a
      s (x + y) = s x + s y) :
    letI := (vectorBundleTranslationAction δ).1.grp
    letI := (vectorBundleTranslationAction δ).2.mod
    TranslationModel H d (vectorBundleTranslationAction δ).1.X
      (vectorBundleTranslationAction δ).2.X :=
  letI := (vectorBundleTranslationAction δ).1.grp
  letI := (vectorBundleTranslationAction δ).2.mod
  { grp := fun Y => ((e₀.app (op Y)).toEquiv).trans (totalSpaceHomEquiv F₀ (H.obj Y)).symm
    pt := fun Y => ((e₁.app (op Y)).toEquiv).trans (totalSpaceHomEquiv F₁ (H.obj Y)).symm
    grp_map := fun {Y Z} f a => by
      refine Eq.trans ?_ (comp_totalSpaceHomEquiv_symm_apply F₀ (H.map f) _).symm
      exact congrArg (totalSpaceHomEquiv F₀ (H.obj Y)).symm
        (ConcreteCategory.congr_hom (e₀.hom.naturality f.op) a)
    pt_map := fun {Y Z} f a => by
      refine Eq.trans ?_ (comp_totalSpaceHomEquiv_symm_apply F₁ (H.map f) _).symm
      exact congrArg (totalSpaceHomEquiv F₁ (H.obj Y)).symm
        (ConcreteCategory.congr_hom (e₁.hom.naturality f.op) a)
    grp_add := fun Y a b => by
      refine (Equiv.symm_apply_eq _).2 ?_
      refine Eq.trans (h₀ Y a b) (Eq.trans ?_ (totalSpaceHomEquiv_translation_mul δ _ _ _).symm)
      exact congrArg₂ (· + ·) ((totalSpaceHomEquiv F₀ (H.obj Y)).apply_symm_apply _).symm
        ((totalSpaceHomEquiv F₀ (H.obj Y)).apply_symm_apply _).symm
    pt_add := fun Y a b => by
      refine (Equiv.symm_apply_eq _).2 ?_
      refine Eq.trans (h₁ Y _ b) (Eq.trans ?_ (totalSpaceHomEquiv_translation_smul δ _ _ _).symm)
      refine congrArg₂ (· + ·) ?_ ((totalSpaceHomEquiv F₁ (H.obj Y)).apply_symm_apply _).symm
      refine Eq.trans ?_ (congrArg (· ≫ (Scheme.Modules.pullback (H.obj Y).hom).map δ.hom)
        ((totalSpaceHomEquiv F₀ (H.obj Y)).apply_symm_apply _).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hd (op Y)) a }

end Model

section Section

variable {C : Type u₂} [Category.{v₂} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- A section of the torsor of an object of `[B/A](U)` over `U` itself trivializes the object, at
the image of the section in `B`. -/
theorem nonempty_trivialization_of_section (U : C) (x : sliceQuotientObjects J A B d U)
    (p : x.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U)))) :
    Nonempty (QuotientObject.Trivialization J A B d U x (x.toB (Over.mk (𝟙 U)) p)) := by
  let hT : IsTerminal (Over.mk (𝟙 U)) := Over.mkIdTerminal
  let sec : x.torsor.sheaf.obj.sections :=
    ⟨fun W => x.torsor.sheaf.obj.map (hT.from W.unop).op p, fun {W W'} f => by
      rw [← comp_apply, ← x.torsor.sheaf.obj.map_comp]
      exact congrArg (fun k => x.torsor.sheaf.obj.map k p) (Quiver.Hom.unop_inj (hT.hom_ext _ _))⟩
  let i := (Sheaf.Torsor.trivialHomEquiv x.torsor).symm sec
  refine ⟨⟨asIso i, fun W c => ?_⟩⟩
  change x.toB W (i.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))) = _
  rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, x.equivariant, x.toB_natural]
  exact congrArg (fun k => ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) c +
    x.toB W (x.torsor.sheaf.obj.map k p)) (Quiver.Hom.unop_inj (hT.hom_ext _ _))

end Section

section Package

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X] {J : GrothendieckTopology X}
  {A B : Sheaf J AddCommGrpCat.{u}} (d : A ⟶ B)
  {F₀ F₁ : FiniteLocallyFreeSheaf S} (δ : F₀ ⟶ F₁)

/-- On a site equivalent to the big fppf site of `S`, let `A` and `B` be the sheaves of sections of
vector bundles `F₀` and `F₁` and `d` the map given by `δ : F₀ ⟶ F₁`. Then the quotient `[B/A]` is
equivalent to the quotient of the total space of `F₁` by the total space of `F₀`: the sheaf torsor
is the sheaf of sections of the geometric torsor, compatibly with the action, the map to `F₁`,
morphisms and restriction, and a section of the geometric torsor trivializes the sheaf torsor. -/
@[blueprint "vector_quotient_torsor_package"]
public theorem exists_vectorQuotient_torsorPackage (H : X ⥤ Over S) [H.IsEquivalence]
    (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J)
    (e₀ : A.obj ⋙ forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₀)
    (e₁ : B.obj ⋙ forget AddCommGrpCat ≅ H.op ⋙ (pullbackSectionsPresheaf S).obj F₁)
    (hd : Functor.whiskerRight d.hom (forget AddCommGrpCat) ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft H.op ((pullbackSectionsPresheaf S).map δ))
    (h₀ : ∀ (U : X) (x y : A.obj.obj (op U)),
      let s (a : A.obj.obj (op U)) : 𝟙_ (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₀.obj := e₀.hom.app (op U) a
      s (x + y) = s x + s y)
    (h₁ : ∀ (U : X) (x y : B.obj.obj (op U)),
      let s (a : B.obj.obj (op U)) : 𝟙_ (H.obj U).left.Modules ⟶
        (Scheme.Modules.pullback (H.obj U).hom).obj F₁.obj := e₁.hom.app (op U) a
      s (x + y) = s x + s y)
    [∀ U, LocallySmall.{u} ((abelianQuotientStack J A B d).obj U)]
    (hP : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).IsPrestack J) :
    letI : GrpObj (vectorBundleTranslationAction δ).1.X := (vectorBundleTranslationAction δ).1.grp
    letI : ModObj (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X :=
      (vectorBundleTranslationAction δ).2.mod
    let P₀ := Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)
    let sheafFibre (U : X) : P₀.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d U :=
      ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)
    ∃ β : P₀ ⟶ H.op.toPseudofunctor.comp (quotientSlice (vectorBundleTranslationAction δ).1.X
        (vectorBundleTranslationAction δ).2.X),
      let geometricFibre (U : X) : P₀.obj ⟨op U⟩ ⥤
          QuotientStackObj (vectorBundleTranslationAction δ).1.X
            (vectorBundleTranslationAction δ).2.X (H.obj U) := (β.app ⟨op U⟩).toFunctor
      (∀ U : X, (geometricFibre U).IsEquivalence) ∧
      ∃ ρ : ∀ (U : X) (z : P₀.obj ⟨op U⟩),
          (Over.post H).op ⋙ yoneda.obj (Over.mk ((geometricFibre U).obj z).π) ≅
            ((sheafFibre U).obj z).torsor.sheaf.obj,
        (∀ (U : X) (z : P₀.obj ⟨op U⟩) (W : Over U) (a₀ : (A.over U).obj.obj (op W))
            (s : (Over.post H).obj W ⟶ Over.mk ((geometricFibre U).obj z).π),
          ((ρ U z).inv.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a₀) • (ρ U z).hom.app (op W) s)).left =
            lift ((totalSpaceHomEquiv F₀ (H.obj W.left)).symm (e₀.hom.app (op W.left) a₀))
              (show H.obj W.left ⟶ ((geometricFibre U).obj z).E from s.left) ≫
                ((geometricFibre U).obj z).act.smul ∧
          e₁.hom.app (op W.left) (((sheafFibre U).obj z).toB W ((ρ U z).hom.app (op W) s)) =
            totalSpaceHomEquiv F₁ (H.obj W.left) (s.left ≫ ((geometricFibre U).obj z).eps)) ∧
        (∀ (U : X) {z z' : P₀.obj ⟨op U⟩} (f : z ⟶ z') (W : Over U)
            (s : (Over.post H).obj W ⟶ Over.mk ((geometricFibre U).obj z).π),
          let fP := (sheafFibre U).map f
          let fG := (geometricFibre U).map f
          ((ρ U z').inv.app (op W)
            (fP.toIso.hom.hom.hom.app (op W) ((ρ U z).hom.app (op W) s))).left = s.left ≫ fG.u) ∧
        (∀ {U U' : X} (h : U' ⟶ U) (z : P₀.obj ⟨op U⟩) (W : Over U'),
          let z' := (P₀.map h.op.toLoc).toFunctor.obj z
          let q := (geometricFibre U).obj z
          let comp : (geometricFibre U').obj z' ⟶ QuotientStack.pullbackObj (H.map h) q :=
            (β.naturality h.op.toLoc).hom.toNatTrans.app z
          ∀ s : (Over.post H).obj W ⟶ Over.mk ((geometricFibre U').obj z').π,
            ∃ v : (Over.post H).obj ((Over.map h).obj W) ⟶ Over.mk q.π,
              v.left = s.left ≫ comp.u ≫ pullback.fst q.π (H.map h) ∧
              (ρ U' z').hom.app (op W) s = (ρ U z).hom.app (op ((Over.map h).obj W)) v) ∧
        (∀ (U : X) (z : P₀.obj ⟨op U⟩)
            (s : (Over.post H).obj (Over.mk (𝟙 U)) ⟶ Over.mk ((geometricFibre U).obj z).π)
            (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))),
          e₁.hom.app (op U) b =
              totalSpaceHomEquiv F₁ (H.obj U) (s.left ≫ ((geometricFibre U).obj z).eps) →
            Nonempty (QuotientObject.Trivialization J A B d U ((sheafFibre U).obj z) b)) := by
  let _ : GrpObj (vectorBundleTranslationAction δ).1.X := (vectorBundleTranslationAction δ).1.grp
  let _ : ModObj (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X :=
    (vectorBundleTranslationAction δ).2.mod
  have : IsAffineHom (vectorBundleTranslationAction δ).1.X.hom :=
    ((totalSpaceScheme S).obj F₀).prop
  have : Smooth (vectorBundleTranslationAction δ).1.X.hom :=
    SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  let M := vectorTranslationModel H d δ e₀ e₁ hd h₀ h₁
  obtain ⟨β, ρ, heq, h1, h2, h3⟩ := exists_geometric_torsor_comparison hJ M hP
  have hpt : ∀ (Y : X) (b : B.obj.obj (op Y)) (v : H.obj Y ⟶ (vectorBundleTranslationAction δ).2.X),
      M.pt Y b = v → e₁.hom.app (op Y) b = totalSpaceHomEquiv F₁ (H.obj Y) v :=
    fun Y b v h => (Equiv.symm_apply_eq _).1 h
  refine ⟨β, heq, ρ, fun U z W a s => ⟨(h1 U z W a s).1, hpt _ _ _ (h1 U z W a s).2⟩,
    fun U {z z'} f W s => h2 U f W s, fun {U U'} h z W s => h3 h z W s, fun U z s b hb => ?_⟩
  have hs := hpt _ _ _ (h1 U z (Over.mk (𝟙 U)) 0 s).2
  have hinj : Function.Injective (e₁.hom.app (op U)) := (e₁.app (op U)).toEquiv.injective
  obtain rfl := hinj (hb.trans hs.symm)
  exact nonempty_trivialization_of_section U _ _

end Package

end HodgeAtoms.Stack
