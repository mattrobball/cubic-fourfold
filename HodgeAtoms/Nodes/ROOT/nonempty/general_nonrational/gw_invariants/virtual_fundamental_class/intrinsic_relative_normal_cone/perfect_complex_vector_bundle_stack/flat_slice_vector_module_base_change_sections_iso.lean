module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

/-- Any natural transformation between the realized pullback and the pulled-back realization
whose induced maps on sections agree with the canonical composition isomorphism for pullback of
scheme modules has invertible components. -/
@[blueprint "flat_slice_vector_module_base_change_sections_iso"]
theorem flatSlice_vectorModuleBaseChangeSectionsIso
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{w} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf T
    let Q := (AsSmall.down : AsSmall.{w, v, max 1 u} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let V' := (Q.obj U').left
    let f := (Q.map g).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let p' := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U')
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let r' := flatSlice_vectorModuleRealizationBundle F site U'
    let G := FiniteLocallyFreeSheaf.toQuasicoherent V ⋙ r.functor
    let G' := FiniteLocallyFreeSheaf.toQuasicoherent V' ⋙ r'.functor
    let e := r.comparison
    let e' := r'.comparison
    ∀ (μ : FiniteLocallyFreeSheaf.pullback f ⋙ G' ⟶ G ⋙ SheafOfModules.overMap W g),
      (∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
        (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
        let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
        let x' := ((μ.app E).val.app (op B)) x
        let B₁ := p'.obj B
        let B₂ := p.obj ((Over.map g).obj B)
        let s₁ := ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj E')).app
          (op B) x).down
        let s₂ := ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B)) x').down
        (Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂ =
        ((Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁) ≫
            eqToHom (congrArg (Scheme.Modules.pullback B₁.hom).obj
              (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
            (Scheme.Modules.pullbackComp B₁.hom f).hom.app E.obj) →
      ∀ (E : FiniteLocallyFreeSheaf V), IsIso ((μ.app E)) := by
  intro T W Q V V' f p p' r r' G G' e e' μ hμ E
  apply Stacks.SheafOfModules.isIso_of_bijective_app
  intro Bop
  obtain ⟨B⟩ := Bop
  set L : (((G ⋙ SheafOfModules.overMap W g).obj E).val.obj (op B)) ≃
      (𝟙_ (p.obj ((Over.map g).obj B)).left.Modules ⟶
        (Scheme.Modules.pullback (p.obj ((Over.map g).obj B)).hom).obj E.obj) :=
    (((forget AddCommGrpCat).mapIso
      ((e.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
        (op ((Over.map g).obj B)))).toEquiv).trans
      (Equiv.ulift.trans
        ((Scheme.Modules.bigSectionsEquiv E.obj (p.obj ((Over.map g).obj B))).trans
          (Iso.homCongr (Scheme.Modules.pullbackObjUnitIso
            (p.obj ((Over.map g).obj B)).hom) (Iso.refl _)))) with hLdef
  set R : (((FiniteLocallyFreeSheaf.pullback f ⋙ G').obj E).val.obj (op B)) ≃
      (𝟙_ (p.obj ((Over.map g).obj B)).left.Modules ⟶
        (Scheme.Modules.pullback (p.obj ((Over.map g).obj B)).hom).obj E.obj) :=
    (((forget AddCommGrpCat).mapIso
      ((e'.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj
        ((FiniteLocallyFreeSheaf.pullback f).obj E))).app (op B))).toEquiv).trans
      (Equiv.ulift.trans
        ((Scheme.Modules.bigSectionsEquiv
            ((FiniteLocallyFreeSheaf.pullback f).obj E).obj (p'.obj B)).trans
          ((Iso.homCongr (Scheme.Modules.pullbackObjUnitIso (p'.obj B).hom)
              (Iso.refl _)).trans
            (Iso.homCongr (Iso.refl _)
              (eqToIso (congrArg (Scheme.Modules.pullback (p'.obj B).hom).obj
                  (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≪≫
                (Scheme.Modules.pullbackComp (p'.obj B).hom f).app E.obj))))) with hRdef
  have key : ∀ x, L (((μ.app E).val.app (op B)) x) = R x := by
    intro x
    have hx := hμ E B x
    dsimp only at hx
    rw [hLdef, hRdef]
    exact hx
  constructor
  · intro a b hab
    apply R.injective
    rw [← key a, ← key b, hab]
  · intro y
    refine ⟨R.symm (L y), ?_⟩
    apply L.injective
    rw [key]
    simp

end HodgeAtoms.Stack
