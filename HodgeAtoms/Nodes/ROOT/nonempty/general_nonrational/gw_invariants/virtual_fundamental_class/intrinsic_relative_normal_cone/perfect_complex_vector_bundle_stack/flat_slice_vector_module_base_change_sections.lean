module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change_sections_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change_sections_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

/-- There exists a natural base-change isomorphism between the chosen realizations.
On sections at every slice object, transporting through the chosen realization
identifications gives the canonical composition isomorphism for pullback of scheme modules. -/
@[blueprint "flat_slice_vector_module_base_change_sections"]
theorem flatSlice_vectorModuleBaseChangeSections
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
    ∃ bc : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ SheafOfModules.overMap W g,
      ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
        (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
        let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
        let x' := ((bc.hom.app E).val.app (op B)) x
        let B₁ := p'.obj B
        let B₂ := p.obj ((Over.map g).obj B)
        let s₁ := ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj E')).app
          (op B) x).down
        let s₂ := ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B)) x').down
        let a := (totalSpaceHomEquiv E' B₁).symm
          ((Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
            Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁)
        let b := (totalSpaceHomEquiv E B₂).symm
          ((Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
            Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂)
        (Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂ =
        ((Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
          Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁) ≫
            eqToHom (congrArg (Scheme.Modules.pullback B₁.hom).obj
              (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
            (Scheme.Modules.pullbackComp B₁.hom f).hom.app E.obj := by
  dsimp only
  obtain ⟨μ, hμ⟩ := flatSlice_vectorModuleBaseChangeSectionsMorphism F site g
  have hiso := flatSlice_vectorModuleBaseChangeSectionsIso F site g μ hμ
  refine ⟨NatIso.ofComponents (fun E => @asIso _ _ _ _ (μ.app E) (hiso E)) ?_, ?_⟩
  · intro E F φ
    rw [asIso_hom, asIso_hom]
    exact μ.naturality φ
  · intro E B x
    exact hμ E B x

end HodgeAtoms.Stack
