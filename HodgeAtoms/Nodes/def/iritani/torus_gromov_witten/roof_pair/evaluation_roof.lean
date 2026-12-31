module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.bundle_section
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.power_section
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T(" B "," Y ")" => CategoryTheory.Functor.obj (Over.map (Over.hom B)) Y
local notation "b(" B "," Y ")" => (Over.homMk (Over.hom Y) rfl : T(B,Y) ⟶ B)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "P(" Y "," n ")" => (∏ᶜ fun _ : Fin n => Y)
local notation "pr(" B "," Y "," n "," k ")" => CategoryTheory.Functor.map (Over.map (Over.hom B)) (Pi.π (fun _ : Fin n => Y) k)

/-- The graph of the two torsor projections gives a smooth common evaluation
scheme, with a section realizing the specified evaluation graph. -/
theorem mixedRankEvaluationRoof (n e e' : ℕ)
    {G H U V L X B C W : Over S}
    [GrpObj G] [GrpObj H] [ModObj G U] [ModObj H V] [ModObj G L]
    {a : G ⊗ X ⟶ X} {a' : H ⊗ X ⟶ X}
    {π : U ⟶ B} {ρ : V ⟶ C} {w : L ⟶ W}
    [IsFppfGTorsor (G := G) π] [IsFppfGTorsor (G := H) ρ] [IsFppfGTorsor (G := G) w]
    {p : G ⟶ H} {i : U ⟶ V} {q : W ⟶ B} {r : W ⟶ C} {σ : B ⟶ W} {j : B ⟶ C}
    [IsSeparated W.hom] [QuasiCompact W.hom] [IsSeparated B.hom]
    (sq : SmoothOfRelativeDimension e q.left) (sr : SmoothOfRelativeDimension e' r.left)
    (l : L ≅ U ⊗ V)
    (hl : l.hom ≫ fst U V ≫ π = w ≫ q) (hm : l.hom ≫ snd U V ≫ ρ = w ≫ r)
    (el : γ[G,L] ≫ l.hom = G ◁ l.hom ≫
      lift (G ◁ fst U V ≫ γ[G,U]) (G ◁ snd U V ≫ p ▷ V ≫ γ[H,V]))
    (ha : (p ⊗ₘ 𝟙 X) ≫ a' = a)
    (hq : σ ≫ q = 𝟙 _) (hr : σ ≫ r = j) (ht : lift (𝟙 U) i ≫ l.inv ≫ w = π ≫ σ)
    {Y : Over B.left} {y : U ⊗ X ⟶ T(B,Y)}
    {Z : Over C.left} {z : V ⊗ X ⟶ T(C,Z)}
    {M : Over W.left} {k : L ⊗ X ⟶ T(W,M)}
    (hY : IsAlgebraicAssociatedBundle γ[G,U] a π Y y)
    (hZ : IsAlgebraicAssociatedBundle γ[H,V] a' ρ Z z)
    (hM : IsAlgebraicAssociatedBundle γ[G,L] a w M k)
    {f : T(B,Y) ⟶ T(C,Z)} (hf : y ≫ f = i ▷ X ≫ z)
    [IsSeparated T(B,P(Y,n)).hom] [QuasiCompact T(B,P(Y,n)).hom] [LocallyOfFiniteType T(B,P(Y,n)).hom]
    (F : T(B,P(Y,n)) ⟶ T(C,P(Z,n)))
    (hF : F ≫ b(C,P(Z,n)) = b(B,P(Y,n)) ≫ j)
    (hp : ∀ d : Fin n, F ≫ pr(C,Z,n,d) = pr(B,Y,n,d) ≫ f) :
    ∃ (u : T(W,M) ⟶ T(B,Y)) (v : T(W,M) ⟶ T(C,Z))
      (g : T(W,P(M,n)) ⟶ T(B,P(Y,n))) (g' : T(W,P(M,n)) ⟶ T(C,P(Z,n)))
      (τ : T(B,P(Y,n)) ⟶ T(W,P(M,n))),
      k ≫ u = (l.hom ≫ fst U V) ▷ X ≫ y ∧ k ≫ v = (l.hom ≫ snd U V) ▷ X ≫ z ∧
      IsPullback u b(W,M) b(B,Y) q ∧ IsPullback v b(W,M) b(C,Z) r ∧
      IsPullback g b(W,P(M,n)) b(B,P(Y,n)) q ∧
      IsPullback g' b(W,P(M,n)) b(C,P(Z,n)) r ∧
      SmoothOfRelativeDimension e g.left ∧ SmoothOfRelativeDimension e' g'.left ∧
      IsSeparated T(W,P(M,n)).hom ∧ QuasiCompact T(W,P(M,n)).hom ∧
      LocallyOfFiniteType T(W,P(M,n)).hom ∧ τ ≫ g = 𝟙 _ ∧ τ ≫ g' = F ∧
      (∀ d : Fin n, g ≫ pr(B,Y,n,d) = pr(W,M,n,d) ≫ u) ∧
      (∀ d : Fin n, g' ≫ pr(C,Z,n,d) = pr(W,M,n,d) ≫ v) := by
  have eu : (𝟙 G ⊗ₘ (l.hom ≫ fst U V)) ≫ γ[G,U] = γ[G,L] ≫ l.hom ≫ fst U V := by
    rw [← Category.assoc, el, Category.assoc, lift_fst, id_tensorHom, whiskerLeft_comp, Category.assoc]
  have ev : (p ⊗ₘ (l.hom ≫ snd U V)) ≫ γ[H,V] = γ[G,L] ≫ l.hom ≫ snd U V := by
    rw [← Category.assoc, el, Category.assoc, lift_snd, tensorHom_def'_assoc,
      whiskerLeft_comp, Category.assoc]
  obtain ⟨u,v,s,pu,pv,su,sb,sv,ku,kv⟩ := associatedBundle_map_section
    (l := l.hom ≫ fst U V) (m := l.hom ≫ snd U V) (t := lift (𝟙 U) i ≫ l.inv)
    (by rw [Category.assoc, hl]) (by rw [Category.assoc, hm]) eu ev ha hq
    (by rw [Category.assoc, ht]) (by simp) (by simp) hY hZ hM hf
  obtain ⟨g,g',τ,pg,pg',tg,tg',gu,gv⟩ :=
    exists_fibrePower_section n Y Z M hq hr pu pv su sb sv F hF hp
  have pb := (pg.map (Over.forget S)).flip
  have sg : SmoothOfRelativeDimension e g.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension e) pb sq
  have sg' : SmoothOfRelativeDimension e' g'.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension e') (pg'.map (Over.forget S)).flip sr
  have : IsSeparated (q.left ≫ B.hom) := by rw [q.w]; infer_instance
  have : QuasiCompact (q.left ≫ B.hom) := by rw [q.w]; infer_instance
  have : IsSeparated g.left := MorphismProperty.of_isPullback (P := @IsSeparated) pb
    (IsSeparated.of_comp q.left B.hom)
  have : QuasiCompact g.left := MorphismProperty.of_isPullback (P := @QuasiCompact) pb
    (QuasiCompact.of_comp q.left B.hom)
  have : Smooth g.left := SmoothOfRelativeDimension.smooth e g.left
  have : LocallyOfFiniteType g.left := inferInstance
  refine ⟨u,v,g,g',τ,ku,kv,pu,pv,pg,pg',sg,sg',?_,?_,?_,tg,tg',gu,gv⟩
  all_goals rw [← g.w]; infer_instance

end HodgeAtoms.Stack
