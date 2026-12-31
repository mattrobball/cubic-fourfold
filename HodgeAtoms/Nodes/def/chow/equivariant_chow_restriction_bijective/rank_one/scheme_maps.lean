module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Every map between the actions on the points of two schemes comes from an equivariant map of
the schemes. -/
theorem exists_equivariant_map_of_schemeActionPoints {S : Scheme.{u}} (G : Grp (Over S))
    {P Q : Over S} [ModObj G.X P] [ModObj G.X Q]
    (f : (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ⟶
      (schemeActionPoints G Q ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∃ (v : P ⟶ Q) (_ : IsModHom G.X v), Nonempty (f ≅ schemeActionMapStrongTrans G v) := by
  let Lab := Grothendieck (deloopedPresheaf (yonedaGrp.obj G))
  let φ : ∀ a : Lab, (a.base.unop ⟶ P) → (a.base.unop ⟶ Q) := fun a x =>
    (((f.app ⟨a⟩).toFunctor.obj ⟨⟨x⟩⟩ :
      ((schemeActionPoints G Q ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩)).down.as
  have nat : ∀ {a b : Lab} (w : a ⟶ b) (x : a.base.unop ⟶ P),
      φ b ((schemeActionPoints G P).map w x) = (schemeActionPoints G Q).map w (φ a x) :=
    fun {a b} w x => ((f.naturality (.toLoc w)).hom.toNatTrans.app ⟨⟨x⟩⟩).eq
  let lab : Over S → Lab := fun U => ⟨op U, SingleObj.star (U ⟶ G.X)⟩
  let arr : ∀ {U V : Over S} (_ : V ⟶ U) (_ : V ⟶ G.X), lab U ⟶ lab V :=
    fun {U V} s g => ⟨s.op, g⟩
  have nat' : ∀ {U V : Over S} (s : V ⟶ U) (g : V ⟶ G.X) (x : U ⟶ P),
      φ (lab V) (g • (s ≫ x) : V ⟶ P) = (g • (s ≫ (φ (lab U) x : U ⟶ Q)) : V ⟶ Q) :=
    fun {U V} s g x => nat (arr s g) x
  let v : P ⟶ Q := φ (lab P) (𝟙 P)
  have hφ : ∀ (U : Over S) (x : U ⟶ P), φ (lab U) x = x ≫ v := by
    intro U x
    have h := nat' x 1 (𝟙 P)
    rwa [one_smul, one_smul, Category.comp_id] at h
  have hv : IsModHom G.X v := by
    constructor
    have h := nat' (SemiCartesianMonoidalCategory.snd G.X P)
      (SemiCartesianMonoidalCategory.fst G.X P) (𝟙 P)
    rw [hφ, Category.comp_id] at h
    have h1 : (SemiCartesianMonoidalCategory.fst G.X P) • (SemiCartesianMonoidalCategory.snd G.X P) =
        γ[G.X, P] := by
      change CartesianMonoidalCategory.lift _ _ ≫ γ[G.X, P] = _
      rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
    rw [h1] at h
    refine h.trans ?_
    change CartesianMonoidalCategory.lift _ _ ≫ γ[G.X, Q] = _
    congr 1
  have h : ∀ a x, ((f.app a).toFunctor.obj x).down.as =
      (((schemeActionMapStrongTrans G v).app a).toFunctor.obj x).down.as := by
    rintro ⟨⟨U, s⟩⟩ x
    exact (hφ U.unop x.down.as).trans (congrArg
      (fun z : ULift.{u + 1} (Discrete (U.unop ⟶ Q)) => z.down.as)
      (schemeActionMapStrongTrans_app_obj G v ⟨U, s⟩ x.down.as)).symm
  let comp : ∀ a, (f.app a).toFunctor ≅ ((schemeActionMapStrongTrans G v).app a).toFunctor :=
    fun a => NatIso.ofComponents (fun x => discreteCat_iso_of_eq (h a x))
      (fun _ => Discrete.hom_eq)
  exact ⟨v, hv, ⟨Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
      (C := ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj a)
      (D := ((schemeActionPoints G Q ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj a) (comp a))
    (fun _ => by
      apply Cat.Hom₂.ext
      ext x
      exact Discrete.hom_eq)⟩⟩

end HodgeAtoms.Stack
