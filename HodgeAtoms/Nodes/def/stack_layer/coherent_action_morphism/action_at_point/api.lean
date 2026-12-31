module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import all TauCeti.CategoryTheory.Grothendieck.SingleObj

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The object `U` with the trivial label, for a group scheme `H`. -/
local notation "lab(" H "; " U ")" => (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)
/-- The restriction of a labelled diagram to the trivial labels. -/
local notation "res(" H "; " act ")" =>
  (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor.comp act

/-- A coherent equivariant map from a scheme `Q` with an action of `H` sends the arrow of labels
`m : (U, 1) ⟶ (V, 1)` to an isomorphism between the translate by `m` of its value at `s` and its
value at the translate of `s` by `m`. -/
theorem coherentEquivariantMap_at_label {S : Scheme.{u}} {H : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((res(H; act)).obj ⟨W⟩))
    {Q : Mod (Over S) H.X} (f : CoherentEquivariantMaps H ⟨act, rfl⟩ Q)
    {V U : Over S} (m : lab(H; U) ⟶ lab(H; V)) (s : U ⟶ Q.X) (s' : V ⟶ Q.X)
    (hm : (show V ⟶ H.X from m.fiber) • (m.base.unop ≫ s) = s') :
    Nonempty ((act.map ⟨m⟩).toFunctor.obj
        (Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q U s f) ≅
      Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q V s' f) := by
  let qU := lab(H; U)
  let qV := lab(H; V)
  let pU : Stack.SchemeActionLabels H Q := ⟨qU, ⟨⟨s⟩⟩⟩
  let pV : Stack.SchemeActionLabels H Q := ⟨qV, ⟨⟨s'⟩⟩⟩
  let arr : pU ⟶ pV := { base := m, fiber := ⟨by exact hm⟩ }
  let xU := f.val.obj pU
  let xV := f.val.obj pV
  let aU := Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q U s f
  let aV := Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q V s' f
  have hcast : ∀ {C₁ C₂ : Cat.{u, u + 1}} (h : C₁ = C₂) (z : C₁),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    intro C₁ C₂ h z
    subst h
    rfl
  have eU : xU.base = qU := Functor.congr_obj f.property pU
  have eV : xV.base = qV := Functor.congr_obj f.property pV
  have hxU : (⟨qU, aU⟩ : act.Grothendieck) = xU :=
    Pseudofunctor.Grothendieck.ext eU.symm (hcast _ _)
  have hxV : xV = (⟨qV, aV⟩ : act.Grothendieck) :=
    Pseudofunctor.Grothendieck.ext eV (hcast _ _).symm
  let ψ : (⟨qU, aU⟩ : act.Grothendieck) ⟶ ⟨qV, aV⟩ :=
    eqToHom hxU ≫ f.val.map arr ≫ eqToHom hxV
  have hbase : ψ.base = m := by
    have hfγ := Functor.congr_hom f.property arr
    change (f.val.map arr).base = eqToHom _ ≫ arr.base ≫ eqToHom _ at hfγ
    have hconj := groth_conj_base hxU (f.val.map arr) hxV
    rw [hfγ] at hconj
    have hcc : ∀ {a b a' b' : Grothendieck (deloopedPresheaf (yonedaGrp.obj H))}
        (h1 : a = a') (h2 : a' = a) (h3 : b = b') (h4 : b' = b) (m : a ⟶ b),
        eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 = m := by
      intro a b a' b' h1 h2 h3 h4 m
      subst h1 h3
      simp
    exact hconj.trans (hcc _ _ _ _ arr.base)
  let homU : (act.map ⟨m⟩).toFunctor.obj aU ⟶ aV := eqToHom (by rw [hbase]; rfl) ≫ ψ.fiber
  have : IsGroupoid (act.obj ⟨lab(H; V)⟩) := hF (op V)
  exact ⟨asIso homU⟩

/-- The restriction along `v : V ⟶ U` of the value of a coherent equivariant map at `s` is its value
at `v ≫ s`. -/
theorem coherentEquivariantMap_at_restrict {S : Scheme.{u}} {H : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((res(H; act)).obj ⟨W⟩))
    {Q : Mod (Over S) H.X} (f : CoherentEquivariantMaps H ⟨act, rfl⟩ Q)
    {V U : Over S} (v : V ⟶ U) (s : U ⟶ Q.X) :
    Nonempty (((res(H; act)).map ⟨v.op⟩).toFunctor.obj
        (Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q U s f) ≅
      Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q V (v ≫ s) f) :=
  coherentEquivariantMap_at_label act hF f
    ((yonedaGrp.obj H).singleObjSection.toFunctor.map v.op) s (v ≫ s) (by
      letI := Q.mod
      change (1 : V ⟶ H.X) • (v ≫ s) = v ≫ s
      exact one_smul _ _)

/-- The translate by `h` of the value of a coherent equivariant map at `x` is its value at
`h • x`. -/
theorem coherentEquivariantMap_at_translate {S : Scheme.{u}} {H : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((res(H; act)).obj ⟨W⟩))
    {Q : Mod (Over S) H.X} (f : CoherentEquivariantMaps H ⟨act, rfl⟩ Q)
    {V : Over S} (h : V ⟶ H.X) (x : V ⟶ Q.X) :
    Nonempty ((act.map ⟨(⟨𝟙 _, h⟩ : lab(H; V) ⟶ lab(H; V))⟩).toFunctor.obj
        (Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q V x f) ≅
      Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ Q V (lift h x ≫ γ[H.X, Q.X]) f) :=
  coherentEquivariantMap_at_label act hF f ⟨𝟙 _, h⟩ x _ (by
    change h • (𝟙 V ≫ x) = lift h x ≫ γ[H.X, Q.X]
    rw [Category.id_comp]
    rfl)

/-- The action sends the point `(h, y)` of the product, for a point `h` of `H` over `V` and an
object `y` over `V`, to the translate of `y` by `h`. -/
theorem coherentActionSliceApp_obj_mk {S : Scheme.{u}} {H : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((res(H; act)).obj ⟨W⟩))
    (hS : (res(H; act)).IsStack (Scheme.fppfTopology.over S))
    (V : Over S) (h : V ⟶ H.X) (y : act.obj ⟨lab(H; V)⟩)
    (z : (groupSchemeActionProduct H.X (StackOver.ofSlice (res(H; act)) hG hS)).X.toSchPseudofunctor.obj
      ⟨op V.left⟩)
    (h₁ : z.fst = ULift.up (Discrete.mk h.left))
    (h₂ : z.snd = SliceExtension.mk (F := res(H; act)) V.hom y) :
    (coherentActionSliceApp hG hS ⟨act, rfl⟩ ⟨op V.left⟩).obj z =
      SliceExtension.mk (F := res(H; act)) V.hom
        ((act.map ⟨(⟨𝟙 _, h⟩ : lab(H; V) ⟶ lab(H; V))⟩).toFunctor.obj y) := by
  obtain ⟨z₁, z₂, e⟩ := z
  dsimp only at h₁ h₂
  subst h₁ h₂
  have ht : sliceExtensionActionGroupPoint hG hS V.left
      (⟨ULift.up (Discrete.mk h.left), SliceExtension.mk (F := res(H; act)) V.hom y, e⟩) = h :=
    Over.OverMorphism.ext (Category.id_comp h.left)
  exact congrArg (fun t : V ⟶ H.X => SliceExtension.mk (F := res(H; act)) V.hom
    ((act.map ⟨(⟨𝟙 _, t⟩ : lab(H; V) ⟶ lab(H; V))⟩).toFunctor.obj y)) ht

/-- If the two components of a point `z` of the product are isomorphic to a point `h` of `H` over
`V` and to an object `y` over `V`, then the action sends `z` to the translate of `y` by `h`, up to
isomorphism. -/
theorem nonempty_coherentActionMorphism_obj_iso {S : Scheme.{u}} {H : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ W : (Over S)ᵒᵖ, IsGroupoid ((res(H; act)).obj ⟨W⟩))
    (hS : (res(H; act)).IsStack (Scheme.fppfTopology.over S))
    (V : Over S) (h : V ⟶ H.X) (y : act.obj ⟨lab(H; V)⟩)
    (z : (groupSchemeActionProduct H.X (StackOver.ofSlice (res(H; act)) hG hS)).X.toSchPseudofunctor.obj
      ⟨op V.left⟩)
    (h₁ : Nonempty (z.fst ≅ ULift.up (Discrete.mk h.left)))
    (h₂ : Nonempty (z.snd ≅ SliceExtension.mk (F := res(H; act)) V.hom y)) :
    Nonempty (((coherentActionMorphism (X := (⟨res(H; act), hG, hS⟩ : FppfSliceStack S))
        ⟨act, rfl⟩).left.app ⟨op V.left⟩).toFunctor.obj z ≅
      SliceExtension.mk (F := res(H; act)) V.hom
        ((act.map ⟨(⟨𝟙 _, h⟩ : lab(H; V) ⟶ lab(H; V))⟩).toFunctor.obj y)) := by
  obtain ⟨z₁, z₂, e⟩ := z
  obtain ⟨i₁⟩ := h₁
  obtain ⟨i₂⟩ := h₂
  let z' : (groupSchemeActionProduct H.X
      (StackOver.ofSlice (res(H; act)) hG hS)).X.toSchPseudofunctor.obj ⟨op V.left⟩ :=
    ⟨_, _, (((schemeOverStack H.X).toBase.app ⟨op V.left⟩).toFunctor.mapIso i₁).symm ≪≫ e ≪≫
      ((StackOver.ofSlice (res(H; act)) hG hS).toBase.app ⟨op V.left⟩).toFunctor.mapIso i₂⟩
  let i : (⟨z₁, z₂, e⟩ : (groupSchemeActionProduct H.X
      (StackOver.ofSlice (res(H; act)) hG hS)).X.toSchPseudofunctor.obj ⟨op V.left⟩) ≅ z' :=
    CategoricalPullback.mkIso i₁ i₂ (by simp [z'])
  exact ⟨(coherentActionSliceApp hG hS ⟨act, rfl⟩ ⟨op V.left⟩).mapIso i ≪≫
    eqToIso (coherentActionSliceApp_obj_mk act hG hS V h y z' rfl rfl)⟩

end HodgeAtoms
