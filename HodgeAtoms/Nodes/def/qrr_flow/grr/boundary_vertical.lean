module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "inc(" X "," T ")" =>
  Pseudofunctor.CoGrothendieck.ι (StackOver.X X).toSchPseudofunctor T

/-- The fibre inclusion of a contravariant pseudofunctor is faithful: it is the composite of
the equivalence onto the fibre of the projection with the inclusion of that fibre. -/
theorem coGrothendieckIota_faithful {𝒮 : Type*} [Category* 𝒮]
    (P : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat) (T : 𝒮) :
    (Pseudofunctor.CoGrothendieck.ι P T).Faithful := by
  have h : (Functor.Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const P T) ⋙
      Functor.Fiber.fiberInclusion).Faithful := Functor.Faithful.comp _ _
  exact h

/-- An arrow between fibre inclusions whose base is the identity is the image of its fibre
arrow, corrected by the unitor of the pseudofunctor. -/
theorem exists_coGrothendieckIota_map_eq_of_base_eq_id {𝒮 : Type*} [Category* 𝒮]
    (P : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat) {T : 𝒮} {x y : P.obj ⟨op T⟩}
    (φ : (Pseudofunctor.CoGrothendieck.ι P T).obj x ⟶
      (Pseudofunctor.CoGrothendieck.ι P T).obj y) (hφ : φ.base = 𝟙 T) :
    ∃ h : x ⟶ y, (Pseudofunctor.CoGrothendieck.ι P T).map h = φ := by
  refine ⟨φ.fiber ≫ eqToHom (congrArg (fun f => (P.map f.op.toLoc).toFunctor.obj y) hφ) ≫
    (P.mapId ⟨op T⟩).hom.toNatTrans.app y, ?_⟩
  ext <;> simp [hφ, ← Cat.Hom₂.comp_app]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The underlying scheme map of the family of an arrow is the underlying scheme map of its
image under the slice-extension total comparison. -/
theorem stableMapFamily_map_base_left (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {a b : Pseudofunctor.CoGrothendieck M(Y,n,β).X.toSchPseudofunctor} (φ : a ⟶ b) :
    ((stableMapFamily Y n β).map φ).base.left =
      ((sliceExtensionTotalComparison
        (degreeStableMapProperty Y n β).fullsubcategory).map φ).base.left :=
  rfl

/-- The family functor sends fibre arrows over a test scheme to arrows whose underlying
scheme map is an `eqToHom`. -/
theorem stableMapFamily_iota_map_base_left_eqToHom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) (T : Scheme.{0})
    {x y : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩} (h : x ⟶ y) :
    ∃ e, ((inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).map h).base.left = eqToHom e := by
  have := degreeStableMapProperty_isClosed Y n β
  have hvert : ∀ {U V : Scheme.{0}} (a : U = T) (b : V = T) {L : U ⟶ V},
      eqToHom a.symm ≫ L ≫ eqToHom b = 𝟙 T → L = eqToHom (a.trans b.symm) := by
    intro U V a b L hk
    calc L = eqToHom a ≫ (eqToHom a.symm ≫ L ≫ eqToHom b) ≫ eqToHom b.symm := by
          simp [Category.assoc, eqToHom_trans]
      _ = eqToHom a ≫ 𝟙 T ≫ eqToHom b.symm := by rw [hk]
      _ = eqToHom (a.trans b.symm) := by simp [eqToHom_trans]
  have k := sliceExtensionTotalComparison_map_base_left
    (degreeStableMapProperty Y n β).fullsubcategory ((inc(M(Y,n,β),T)).map h)
  rw [Pseudofunctor.CoGrothendieck.ι_map_base] at k
  exact ⟨((inc(M(Y,n,β),T)).obj x).fiber.2.trans
    (((inc(M(Y,n,β),T)).obj y).fiber.2).symm,
    (stableMapFamily_map_base_left Y n β ((inc(M(Y,n,β),T)).map h)).trans
      (hvert ((inc(M(Y,n,β),T)).obj x).fiber.2 ((inc(M(Y,n,β),T)).obj y).fiber.2 k)⟩

/-- An arrow between fibre inclusions whose image family arrow is vertical has identity
base. -/
theorem stableMapFamily_map_base_eq_id_of_base_left_eqToHom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) (T : Scheme.{0})
    {x y : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩}
    (φ : (inc(M(Y,n,β),T)).obj x ⟶ (inc(M(Y,n,β),T)).obj y)
    {e : ((inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).obj x).base.left =
      ((inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).obj y).base.left}
    (he : ((stableMapFamily Y n β).map φ).base.left = eqToHom e) :
    φ.base = 𝟙 T := by
  have := degreeStableMapProperty_isClosed Y n β
  have eqToHom_self : ∀ {X : Scheme.{0}} (k : X = X), eqToHom k = 𝟙 X := by
    intro X k
    rw [Subsingleton.elim k rfl]
    simp
  have k := sliceExtensionTotalComparison_map_base_left
    (degreeStableMapProperty Y n β).fullsubcategory φ
  have hL : ((sliceExtensionTotalComparison
      (degreeStableMapProperty Y n β).fullsubcategory).map φ).base.left = eqToHom e := by
    rw [← stableMapFamily_map_base_left Y n β φ]
    exact he
  have hφbase : φ.base = eqToHom
      ((((inc(M(Y,n,β),T)).obj x).fiber.2).symm.trans (e.trans
        ((inc(M(Y,n,β),T)).obj y).fiber.2)) := by
    rw [← k, hL]
    simp [eqToHom_trans]
  exact hφbase.trans (eqToHom_self _)

/-- Every vertical arrow between attached families over a test scheme is the image of a
fibre arrow, assuming the family functor is full. -/
theorem exists_stableMapFamily_iota_map_eq_of_base_left_eqToHom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    [(stableMapFamily Y n β).Full] (T : Scheme.{0})
    {x y : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩}
    (f : (inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).obj x ⟶
      (inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).obj y)
    (hf : ∃ e, f.base.left = eqToHom e) :
    ∃ h : x ⟶ y, (inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).map h = f := by
  obtain ⟨φ, hφ⟩ := Functor.Full.map_surjective (F := stableMapFamily Y n β)
    (X := (inc(M(Y,n,β),T)).obj x) (Y := (inc(M(Y,n,β),T)).obj y) f
  obtain ⟨e, he⟩ := hf
  have he' : ((stableMapFamily Y n β).map φ).base.left = eqToHom e := by
    rw [hφ]
    exact he
  have hφid : φ.base = 𝟙 T :=
    stableMapFamily_map_base_eq_id_of_base_left_eqToHom Y n β T φ he'
  obtain ⟨h, hh⟩ := exists_coGrothendieckIota_map_eq_of_base_eq_id _ φ hφid
  exact ⟨h, (congrArg (stableMapFamily Y n β).map hh).trans hφ⟩

/-- Over a fixed test scheme, the stable-map family functor is injective on arrows of the
fibre, sends them to arrows whose underlying scheme map is an `eqToHom`, and every arrow
between the attached families whose underlying scheme map is an `eqToHom` comes from a
unique arrow of the fibre. -/
theorem qrrFamilyVertical (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    [(stableMapFamily Y n β).Full] [(stableMapFamily Y n β).Faithful]
    (T : Scheme.{0}) (x y : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) :
  let F := inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β
  Function.Injective (F.map (X := x) (Y := y)) ∧
  (∀ h : x ⟶ y, ∃ e, (F.map h).base.left = eqToHom e) ∧
  ∀ f : F.obj x ⟶ F.obj y, (∃ e, f.base.left = eqToHom e) → ∃ h : x ⟶ y, F.map h = f := by
  have hinj : Function.Injective
      ((inc(M(Y,n,β),T) ⋙ stableMapFamily Y n β).map (X := x) (Y := y)) := by
    intro a b hab
    have hι : (inc(M(Y,n,β),T)).map a = (inc(M(Y,n,β),T)).map b :=
      Functor.Faithful.map_injective (F := stableMapFamily Y n β) hab
    haveI : (inc(M(Y,n,β),T)).Faithful := coGrothendieckIota_faithful _ T
    exact Functor.Faithful.map_injective hι
  exact ⟨hinj, fun h => stableMapFamily_iota_map_base_left_eqToHom Y n β T h,
    fun f hf => exists_stableMapFamily_iota_map_eq_of_base_left_eqToHom Y n β T f hf⟩

end HodgeAtoms
