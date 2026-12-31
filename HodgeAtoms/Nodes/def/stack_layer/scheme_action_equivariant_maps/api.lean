module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps

/-! # Evaluation API for `schemeAction_evalMap` and `coherentEquivariantMap_at` -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- For a coherent action coming from a `G`-scheme `P`, every coherent equivariant map
`f : CoherentEquivariantMaps G A Q` corresponds to a `G`-equivariant scheme morphism
`ev f : Q ⟶ ⟨P⟩` such that evaluating `f` at any section `s : U ⟶ Q.X` recovers
`s ≫ (ev f).hom`, compatibly with morphisms and precomposition. -/
theorem coherentEquivariantMap_at_scheme_eval_exists
    {S : Scheme.{u}} (G : Grp (Over S)) (P : Over S) [ModObj G.X P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (rep : F = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
    (hA : A.action = (schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    let Pmod : Mod (Over S) G.X := { X := P, mod := inferInstance }
    ∃ ev : ∀ {Q : Mod (Over S) G.X}, CoherentEquivariantMaps G A Q → (Q ⟶ Pmod),
      (∀ {Q : Mod (Over S) G.X} (U : Over S) (s : U ⟶ Q.X) (f : CoherentEquivariantMaps G A Q),
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) =>
          K.obj ⟨op U⟩) rep)).toFunctor.obj
            (coherentEquivariantMap_at G A Q U s f)).down.as = s ≫ (ev f).hom) ∧
      (∀ {Q : Mod (Over S) G.X} {f₁ f₂ : CoherentEquivariantMaps G A Q},
        (f₁ ⟶ f₂) → ev f₁ = ev f₂) ∧
      (∀ {Q₁ Q₂ : Mod (Over S) G.X} (m : Q₁ ⟶ Q₂) (f : CoherentEquivariantMaps G A Q₂),
        ev ((coherentEquivariantMapsPrecomp G A m).obj f) = m ≫ ev f) := by
  intro Pmod
  rcases A with ⟨act, hrest⟩
  dsimp only at hA
  subst rep
  subst hA
  refine ⟨fun f => schemeAction_evalMap G P f, ?_, ?_, ?_⟩
  · intro Q U s f
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let p : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
    let x₀ : SchemeActionLabels G Q :=
      ⟨⟨op Q.X, SingleObj.star (((yonedaGrp.obj G).obj (op Q.X)) : Type u)⟩, ⟨⟨𝟙 Q.X⟩⟩⟩
    let uBase : x₀.base ⟶ p.base := ⟨s.op, (1 : U ⟶ G.X)⟩
    let u : x₀ ⟶ p := ⟨uBase, ⟨by
      change (1 : U ⟶ G.X) • (s ≫ 𝟙 Q.X) = s
      rw [Category.comp_id, one_smul]⟩⟩
    have hmap := schemeAction_ptOf_map G P f u
    change (1 : U ⟶ G.X) • (s ≫ schemeAction_ptOf G P f x₀) = schemeAction_ptOf G P f p at hmap
    rw [one_smul] at hmap
    refine Eq.trans ?_ hmap.symm
    dsimp only [coherentEquivariantMap_at, schemeAction_ptOf]
    have hgen : ∀ (a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)))
        (ea : a = b)
        (xf : ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩),
        ((eqToHom (congrArg (fun c =>
            ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨c⟩) ea)).toFunctor.obj
          xf).down.as =
        eqToHom (congrArg (fun c => c.base.unop) ea.symm) ≫ xf.down.as := by
      rintro a rfl xf
      exact (Category.id_comp (show unop b.base ⟶ P from xf.down.as)).symm
    have htr : ((eqToHom (rfl : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨op U⟩ =
        (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨op U⟩)).toFunctor.obj
        ((eqToHom ((congrArg (fun a => ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩)
            (Functor.congr_obj f.property p)).trans
          (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) hrest))).toFunctor.obj
          (f.val.obj p).fiber)).down.as =
        ((eqToHom (congrArg (fun a => ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩)
            (Functor.congr_obj f.property p))).toFunctor.obj (f.val.obj p).fiber).down.as := by
      have hgen2 : ∀ {C₁ C₂ C₃ : Cat.{u, u + 1}}
          (h₁ : C₁ = C₂) (h₂ : C₂ = C₃)
          (e₂ : C₂ = (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨op U⟩)
          (e₃ : C₃ = (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P)).obj ⟨op U⟩)
          (z : C₁),
          ((eqToHom e₃).toFunctor.obj ((eqToHom (h₁.trans h₂)).toFunctor.obj z)).down.as =
            ((eqToHom e₂).toFunctor.obj ((eqToHom h₁).toFunctor.obj z)).down.as := by
        rintro _ _ _ rfl rfl e₂ e₃ z
        rfl
      exact hgen2
        (congrArg (fun a => ((schemeActionPoints G P ⋙ discreteCat.{u, u + 1}).toPseudofunctor').obj ⟨a⟩)
          (Functor.congr_obj f.property p))
        (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) hrest)
        rfl rfl (f.val.obj p).fiber
    exact htr.trans (hgen (f.val.obj p).base (Functor.congr_obj f.property p) (f.val.obj p).fiber)
  · intro Q f₁ f₂ α
    obtain ⟨_, _, _, h2, h3, -, -⟩ :=
      schemeAction_equivariantMaps_spec G P ⟨_, hrest⟩ rfl
    exact congrArg (schemeAction_evalMap G P) (h3 (h2 α))
  · intro Q₁ Q₂ m f
    exact schemeAction_eval_precomp G P m f ((coherentEquivariantMapsPrecomp G ⟨_, hrest⟩ m).obj f) rfl

end HodgeAtoms.Stack
