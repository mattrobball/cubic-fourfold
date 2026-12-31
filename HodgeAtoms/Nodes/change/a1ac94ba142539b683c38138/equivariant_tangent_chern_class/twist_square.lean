module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_descent
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_action

public noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open Stack
universe u

/-- Effectivity in the slice gives an invariant map forming a pullback square. -/
theorem descend_over_of_local_sections {S : Scheme.{u}} {U B : Over S} {π : U ⟶ B}
    [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    {X : Over U} (D : TauCeti.DescentDatum π X) {I : Type*}
    (O : I → B.left.Opens) (hO : (⨆ i, O i) = ⊤)
    (s : ∀ i, (O i).toScheme ⟶ U.left) (hs : ∀ i, s i ≫ π.left = (O i).ι) :
    ∃ (V : Over B.left) (q : X.left ⟶ (Over.map B.hom).obj V),
      IsPullback q X.hom (Over.homMk V.hom rfl : (Over.map B.hom).obj V ⟶ B) π ∧
      D.act ≫ q = pullback.snd π (X.hom ≫ π) ≫ q := by
  let F := Over.forget S
  have hflat : Flat (F.map π) := ‹Flat π.left›
  have hsurj : Surjective (F.map π) := ‹Surjective π.left›
  have hqc : QuasiCompact (F.map π) := ‹QuasiCompact π.left›
  obtain ⟨V, g, hg⟩ := effective_of_local_sections (D.map F) O hO s hs
  let f := g.inv
  let c : X.left.left ⟶ V.left := f.hom.left ≫ pullback.fst V.hom (F.map π)
  have hw : c ≫ V.hom = X.hom.left ≫ π.left := by
    unfold c
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ π.left) (Over.w f.hom)
  let q : X.left ⟶ (Over.map B.hom).obj V := Over.homMk c (by
    change c ≫ V.hom ≫ B.hom = X.left.hom
    rw [← Category.assoc, hw, Category.assoc, Over.w, Over.w])
  refine ⟨V, q, ?_, ?_⟩
  · apply IsPullback.of_map_of_faithful F
    change IsPullback c X.hom.left V.hom π.left
    have hi : IsIso f.hom.left := (Over.forget (F.obj U)).map_isIso f.hom
    exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso f.hom.left) rfl (Over.w f.hom)
  · have hinv : (D.map F).act ≫ c = pullback.snd (F.map π) (F.map X.hom ≫ F.map π) ≫ c := by
      unfold c
      rw [← f.map_act_assoc, TauCeti.DescentDatum.baseChange_act_fst]
      simp
    rw [TauCeti.DescentDatum.map_act, Category.assoc] at hinv
    apply F.map_injective
    rw [F.map_comp, F.map_comp]
    apply (cancel_epi (TauCeti.DescentDatum.mapActionIso F π X).hom).mp
    rw [TauCeti.DescentDatum.mapActionIso_hom_snd_assoc]
    exact hinv

/-- A Zariski locally split fppf torsor admits an associated scheme bundle
for every scheme with a group action. -/
theorem exists_algebraicAssociatedBundle_of_sections {S : Scheme.{u}} {G U B : Over S}
    [GrpObj G] [ModObj G U] (π : U ⟶ B) [hπ : IsFppfGTorsor (G := G) π]
    [QuasiCompact π.left] (Y : Over S) [ModObj G Y] {I : Type*}
    (O : I → B.left.Opens) (hO : (⨆ i, O i) = ⊤)
    (s : ∀ i, Over.mk ((O i).ι ≫ B.hom) ⟶ U)
    (hs : ∀ i, s i ≫ π = Over.homMk (O i).ι rfl) :
    ∃ (V : Over B.left) (q : U ⊗ Y ⟶ (Over.map B.hom).obj V),
      IsAlgebraicAssociatedBundle γ[G, U] γ[G, Y] π V q := by
  obtain ⟨D, hD⟩ := exists_associated_descent (G := G) π Y
  obtain ⟨V, q, hpb, hq⟩ := descend_over_of_local_sections D O hO
    (fun i => (s i).left) (fun i => congrArg Over.Hom.left (hs i))
  refine ⟨V, q, (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mpr ⟨hpb, ?_⟩⟩
  let b := snd G (U ⊗ Y)
  let g := fst G (U ⊗ Y)
  let a := G ◁ fst U Y ≫ γ[G, U]
  have ha : a ≫ π = b ≫ fst U Y ≫ π := by
    unfold a b
    rw [Category.assoc, hπ.actOver, whiskerLeft_snd_assoc]
  let r := pullback.lift (f := π) (g := fst U Y ≫ π) a b ha
  have h₁ : g • (b ≫ fst U Y) = a := by
    rw [Hom.smul_def]
    congr 1
  have h₂ : g • (b ≫ snd U Y) = G ◁ snd U Y ≫ γ[G, Y] := by
    rw [Hom.smul_def]
    congr 1
  have ht := hD r g (by simpa only [r, pullback.lift_fst, pullback.lift_snd_assoc] using h₁)
  change D.act ≫ q = pullback.snd π (fst U Y ≫ π) ≫ q at hq
  have h := congrArg (r ≫ ·) hq
  rw [← Category.assoc, ht, ← Category.assoc] at h
  simpa only [r, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc, h₂] using h

end HodgeAtoms
