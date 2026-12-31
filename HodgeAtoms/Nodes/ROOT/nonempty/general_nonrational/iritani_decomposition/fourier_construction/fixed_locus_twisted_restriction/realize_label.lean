module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.infinite_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_loop
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Every label occurs as the inverse group point on the fibre of the product. -/
theorem bigJFixed_realize_label (G : Grp (Over S)) (F : FppfSliceStack S)
    (x : F.val.obj ⟨op (Over.mk (𝟙 S))⟩) (g : Over.mk (𝟙 S) ⟶ G.X) :
    let b := (inclFibre (F := F.val) S (𝟙 S)).obj x
    ∃ (a : (schemeOverStack G.X).X.toSchPseudofunctor.obj ⟨op S⟩)
      (i : ((schemeOverStack G.X).toBase.app ⟨op S⟩).toFunctor.obj a ≅
      ((StackOver.ofSlice F.val F.property.1 F.property.2).toBase.app ⟨op S⟩).toFunctor.obj b),
    (𝟙 (Over.mk (𝟙 S))) ≫ (((yonedaGrp.map (Iso.refl G).hom).app (op b.1.base)).hom
      (sliceExtensionActionGroupPoint (T := G) (F := F.val)
        F.property.1 F.property.2 S ⟨a,b,i⟩))⁻¹ = g := by
  intro b
  let a : (schemeOverStack (G).X).X.toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨(g⁻¹).left⟩⟩
  let i : ((schemeOverStack (G).X).toBase.app ⟨op S⟩).toFunctor.obj a ≅
      ((StackOver.ofSlice F.val F.property.1 F.property.2).toBase.app ⟨op S⟩).toFunctor.obj b := by
    apply eqToIso
    exact congrArg (fun t : S ⟶ S => (⟨⟨t⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))
      (Over.w (g⁻¹))

  refine ⟨a,i,?_⟩
  have eq : sliceExtensionActionGroupPoint (T := G) (F := F.val)
      F.property.1 F.property.2 S ⟨a,b,i⟩ = g⁻¹ := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _

  rw [eq]
  change 𝟙 _ ≫ ((g⁻¹) ≫ 𝟙 _)⁻¹ = g
  rw [Category.comp_id, inv_inv, Category.id_comp]
end HodgeAtoms
