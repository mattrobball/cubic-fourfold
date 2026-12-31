module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_target_cartesian
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms
universe u
local notation "T(" B "," Y ")" => CategoryTheory.Functor.obj (Over.map (Over.hom B)) Y
local notation "b(" B "," Y ")" => (Over.homMk (Over.hom Y) rfl : T(B,Y) ⟶ B)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Cartesian maps of associated bundles admit a common section inducing the
given graph whenever the maps of torsors have a compatible graph lift. -/
theorem associatedBundle_map_section {S : Scheme.{u}}
    {G H U V L X B C W : Over S}
    [GrpObj G] [GrpObj H] [ModObj G U] [ModObj H V] [ModObj G L]
    {a : G ⊗ X ⟶ X} {a' : H ⊗ X ⟶ X}
    {π : U ⟶ B} {ρ : V ⟶ C} {w : L ⟶ W}
    [Stack.IsFppfGTorsor (G := G) π] [Stack.IsFppfGTorsor (G := H) ρ]
    [Stack.IsFppfGTorsor (G := G) w]
    {p : G ⟶ H} {i : U ⟶ V} {q : W ⟶ B} {r : W ⟶ C} {σ : B ⟶ W}
    {l : L ⟶ U} {m : L ⟶ V} {t : U ⟶ L}
    (hl : l ≫ π = w ≫ q) (hm : m ≫ ρ = w ≫ r)
    (el : (𝟙 G ⊗ₘ l) ≫ γ[G,U] = γ[G,L] ≫ l)
    (em : (p ⊗ₘ m) ≫ γ[H,V] = γ[G,L] ≫ m)
    (ha : (p ⊗ₘ 𝟙 X) ≫ a' = a)
    (hq : σ ≫ q = 𝟙 _) (ht : t ≫ w = π ≫ σ)
    (htl : t ≫ l = 𝟙 _) (htm : t ≫ m = i)
    {Y : Over B.left} {y : U ⊗ X ⟶ T(B,Y)}
    {Z : Over C.left} {z : V ⊗ X ⟶ T(C,Z)}
    {M : Over W.left} {k : L ⊗ X ⟶ T(W,M)}
    (hY : IsAlgebraicAssociatedBundle γ[G,U] a π Y y)
    (hZ : IsAlgebraicAssociatedBundle γ[H,V] a' ρ Z z)
    (hM : IsAlgebraicAssociatedBundle γ[G,L] a w M k)
    {f : T(B,Y) ⟶ T(C,Z)} (hf : y ≫ f = i ▷ X ≫ z) :
    ∃ (u : T(W,M) ⟶ T(B,Y)) (v : T(W,M) ⟶ T(C,Z)) (s : T(B,Y) ⟶ T(W,M)),
      IsPullback u b(W,M) b(B,Y) q ∧ IsPullback v b(W,M) b(C,Z) r ∧
      s ≫ u = 𝟙 _ ∧ s ≫ b(W,M) = b(B,Y) ≫ σ ∧ s ≫ v = f ∧
      k ≫ u = l ▷ X ≫ y ∧ k ≫ v = m ▷ X ≫ z := by
  obtain ⟨u,_,hu,pu⟩ := associatedBundle_map_isPullback hl el (by simp) hM hY
  obtain ⟨v,_,hv,pv⟩ := associatedBundle_map_isPullback hm em ha hM hZ
  have h : 𝟙 _ ≫ b(B,Y) = (b(B,Y) ≫ σ) ≫ q := by
    rw [Category.assoc,hq,Category.comp_id,Category.id_comp]
  let s := pu.lift (𝟙 _) (b(B,Y) ≫ σ) h
  have su : s ≫ u = 𝟙 _ := pu.lift_fst _ _ _
  have sb : s ≫ b(W,M) = b(B,Y) ≫ σ := pu.lift_snd _ _ _
  refine ⟨u,v,s,pu,pv,su,sb,?_,hu,hv⟩
  have py := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY).1
  have pk := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hM).1
  have hs : y ≫ s = t ▷ X ≫ k := by
    apply pu.hom_ext
    · rw [Category.assoc, su, Category.comp_id, Category.assoc, hu,
        ← comp_whiskerRight_assoc, htl, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, sb, ← Category.assoc, py.w, Category.assoc,
        Category.assoc (t ▷ X), pk.w, whiskerRight_fst_assoc, ht]
  have pb : IsPullback y.left (fst U X).left Y.hom π.left := py.map (Over.forget S)
  have : Flat y.left := MorphismProperty.of_isPullback (P := @Flat) pb.flip
    (Stack.IsFppfGTorsor.isFlat (G := G))
  have : Surjective y.left := MorphismProperty.of_isPullback (P := @Surjective) pb.flip
    (Stack.IsFppfGTorsor.isSurjective (G := G))
  have : Epi y.left := Flat.epi_of_flat_of_surjective y.left
  have he : y ≫ s ≫ v = y ≫ f := by
    rw [← Category.assoc, hs, Category.assoc, hv, ← comp_whiskerRight_assoc, htm, hf]
  apply Over.OverMorphism.ext
  apply (cancel_epi y.left).mp
  exact congrArg Over.Hom.left he

end HodgeAtoms
