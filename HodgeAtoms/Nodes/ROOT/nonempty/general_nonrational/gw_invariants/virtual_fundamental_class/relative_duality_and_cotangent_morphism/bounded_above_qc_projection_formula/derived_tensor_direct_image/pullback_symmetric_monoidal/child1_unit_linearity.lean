module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Obj
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and a sheaf of R-modules M, the sectionwise geometric unit map from M to the direct image of the inverse image of M preserves addition and R-scalar multiplication. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_unit_linearity"]
theorem moduleInverseImageDirectImageUnitLinearity
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (V : Cᵒᵖ) :
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let N := (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj
      ((moduleInverseImage φ.geometric R).obj M)
    let u : M.val.obj V → N.val.obj V := (φ.geometric.adj.unit.app X).hom.app V
    (∀ x y : M.val.obj V, u (x + y) = u x + u y) ∧
    (∀ (r : (ringCatSheaf R).obj.obj V) (x : M.val.obj V), u (r • x) = r • u x) := by
  intro X N u
  let f := φ.geometric
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  letI : AddGrpObj X := moduleSheafAdditiveObject R M
  let M' := (moduleInverseImage f R).obj M
  let ψ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
    { geometric := f, structureMap := 𝟙 _ }
  let aRing := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    (((RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv R
      ((ringedInverseImage f).obj R)) ψ.structureMap)
  have _hN : N = (SheafOfModules.restrictScalars aRing).obj
      (moduleDirectImageOverDirectImageRing ψ M') := rfl
  have _hY : (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M' = f.L.obj X := rfl
  constructor
  · intro x y
    -- The geometric unit is monoidal, so it preserves the addition transported
    -- along `f.L ⋙ f.R`.
    have hmor : AddMonObj.add (X := X) ≫ f.adj.unit.app X =
        (f.adj.unit.app X ⊗ₘ f.adj.unit.app X) ≫
          AddMonObj.add (X := (f.L ⋙ f.R).obj X) := by
      rw [Functor.obj.σ_def, ← Category.assoc]
      have hnat := f.adj.unit.naturality (AddMonObj.add (X := X))
      simp only [Functor.id_map] at hnat
      rw [hnat]
      have hten := NatTrans.IsMonoidal.tensor (τ := f.adj.unit) X X
      simp only [id_μ, Category.id_comp] at hten
      rw [hten]
      rfl
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hmor) V) (x, y)
    have hsrc : (AddMonObj.add (X := X)).hom.app V (x, y) = x + y := rfl
    -- Target addition is the direct image of the inverse-image addition, which is
    -- the transport of `X`'s addition along `f.L ⋙ f.R`.
    have hpt (W : Dᵒᵖ) (a b : M'.val.obj W) :
        a + b = (AddMonObj.add (X := f.L.obj X)).hom.app W (a, b) := by
      rfl
    have hmorL : (moduleSheafAdditiveObject ((ringedInverseImage f).obj R) M').add =
        AddMonObj.add (X := f.L.obj X) := by
      apply InducedCategory.hom_ext
      ext W z
      rfl
    have hNadd : u x + u y =
        (μ f.R (f.L.obj X) (f.L.obj X) ≫
          f.R.map (moduleSheafAdditiveObject ((ringedInverseImage f).obj R) M').add).hom.app V
          (u x, u y) := rfl
    have hμ : μ (f.L ⋙ f.R) X X =
        μ f.R (f.L.obj X) (f.L.obj X) ≫ f.R.map (μ f.L X X) :=
      Functor.Monoidal.μ_comp f.L f.R X X
    have htgt : (AddMonObj.add (X := (f.L ⋙ f.R).obj X)).hom.app V (u x, u y) =
        u x + u y := by
      rw [hNadd]
      congr 1
      rw [Functor.obj.σ_def, hμ, Functor.comp_map, Category.assoc, ← f.R.map_comp,
        ← Functor.obj.σ_def, ← hmorL]
      rfl
    have hL : ((AddMonObj.add (X := X) ≫ f.adj.unit.app X).hom.app V) (x, y) = u (x + y) := by
      rw [InducedCategory.comp_hom, NatTrans.comp_app]
      change ((f.adj.unit.app X).hom.app V) (((AddMonObj.add (X := X)).hom.app V) (x, y)) = u (x + y)
      rw [hsrc]
    have hR :
        (((f.adj.unit.app X ⊗ₘ f.adj.unit.app X) ≫
          AddMonObj.add (X := (f.L ⋙ f.R).obj X)).hom.app V) (x, y) = u x + u y := by
      rw [InducedCategory.comp_hom, NatTrans.comp_app]
      change (AddMonObj.add (X := (f.L ⋙ f.R).obj X)).hom.app V
        (((f.adj.unit.app X ⊗ₘ f.adj.unit.app X).hom.app V) (x, y)) = u x + u y
      have hpair :
          ((f.adj.unit.app X ⊗ₘ f.adj.unit.app X).hom.app V) (x, y) = (u x, u y) := by
        rfl
      rw [hpair]
      exact htgt
    exact (hL.symm.trans happ).trans hR
  · intro r x
    let SR := (sheafCompose J (forget CommRingCat.{w})).obj R
    have hsrcS : (moduleSheafScalarAction R M).hom.app V (r, x) = r • x := rfl
    have hmorS : moduleSheafScalarAction R M ≫ f.adj.unit.app X =
        (f.adj.unit.app SR ⊗ₘ f.adj.unit.app X) ≫
          (μ (f.L ⋙ f.R) SR X ≫ (f.L ⋙ f.R).map (moduleSheafScalarAction R M)) := by
      have hnat := f.adj.unit.naturality (moduleSheafScalarAction R M)
      simp only [Functor.id_map] at hnat
      rw [hnat, ← Category.assoc]
      congr 1
      have hten := NatTrans.IsMonoidal.tensor (τ := f.adj.unit) SR X
      simp only [id_μ, Category.id_comp] at hten
      exact hten
    have happS := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hmorS) V) (r, x)
    have hLS : ((moduleSheafScalarAction R M ≫ f.adj.unit.app X).hom.app V) (r, x) =
        u (r • x) := by
      rw [InducedCategory.comp_hom, NatTrans.comp_app]
      change ((f.adj.unit.app X).hom.app V)
        (((moduleSheafScalarAction R M).hom.app V) (r, x)) = u (r • x)
      rw [hsrcS]
    let SRing := (sheafCompose K (forget CommRingCat.{w})).obj ((ringedInverseImage f).obj R)
    let sa' := moduleSheafScalarAction ((ringedInverseImage f).obj R) M'
    have hNsmul : r • u x =
        (μ f.R SRing (f.L.obj X) ≫ f.R.map sa').hom.app V
          ((RingCat.Hom.hom (aRing.hom.app V)) r, u x) := rfl
    rw [← hLS, happS, hNsmul]
    rw [InducedCategory.comp_hom, NatTrans.comp_app]
    change
      ((μ (f.L ⋙ f.R) SR X ≫ (f.L ⋙ f.R).map (moduleSheafScalarAction R M)).hom.app V)
        (((f.adj.unit.app SR ⊗ₘ f.adj.unit.app X).hom.app V) (r, x)) =
      (μ f.R SRing (f.L.obj X) ≫ f.R.map sa').hom.app V
        ((RingCat.Hom.hom (aRing.hom.app V)) r, u x)
    have hpair :
        ((f.adj.unit.app SR ⊗ₘ f.adj.unit.app X).hom.app V) (r, x) =
          ((f.adj.unit.app SR).hom.app V r, u x) := by
      rfl
    rw [hpair]
    rw [Functor.comp_map]
    rw [Functor.Monoidal.μ_comp f.L f.R SR X]
    rw [Category.assoc, ← Functor.map_comp]
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app R
    let w := e.inv ▷ f.L.obj X
    let saL := μ f.L SR X ≫ f.L.map (moduleSheafScalarAction R M)
    have hsa' : sa' = w ≫ saL := by
      apply InducedCategory.hom_ext
      ext W z
      rfl
    have hmc : f.R.map (w ≫ saL) = f.R.map w ≫ f.R.map saL := f.R.map_comp w saL
    rw [hsa']
    rw [InducedCategory.comp_hom, NatTrans.comp_app]
    have happMC := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hmc) V)
    have hRHS :
        (ConcreteCategory.hom
          ((CategoryTheory.CategoryStruct.comp (μ f.R SRing (f.L.obj X))
            (f.R.map (w ≫ saL))).hom.app V))
          ((RingCat.Hom.hom (aRing.hom.app V)) r, u x) =
        (ConcreteCategory.hom
          (CategoryTheory.CategoryStruct.comp
            ((μ f.R SRing (f.L.obj X)).hom.app V)
            ((f.R.map (w ≫ saL)).hom.app V)))
          ((RingCat.Hom.hom (aRing.hom.app V)) r, u x) := rfl
    rw (config := { transparency := .default }) [hRHS]
    conv_rhs => rw (config := { transparency := .default }) [happMC]
    conv_rhs => rw (config := { transparency := .default }) [InducedCategory.comp_hom, NatTrans.comp_app]
    change
      (ConcreteCategory.hom ((f.R.map saL).hom.app V))
        ((ConcreteCategory.hom ((μ f.R (f.L.obj SR) (f.L.obj X)).hom.app V))
          (((f.adj.unit.app SR).hom.app V) r, u x)) =
      (ConcreteCategory.hom ((f.R.map saL).hom.app V))
        ((ConcreteCategory.hom ((f.R.map w).hom.app V))
          ((ConcreteCategory.hom ((μ f.R SRing (f.L.obj X)).hom.app V))
            ((RingCat.Hom.hom (aRing.hom.app V)) r, u x)))
    congr 1
    have hkey : (f.R.map e.inv).hom.app V ((RingCat.Hom.hom (aRing.hom.app V)) r) =
        (f.adj.unit.app SR).hom.app V r := by
      have h1 : (e.inv : f.L.obj SR ⟶ f.L.obj SR) = 𝟙 (f.L.obj SR) := by
        apply InducedCategory.hom_ext
        ext W z
        rfl
      have hid : ∀ y : (f.R.obj (f.L.obj SR)).obj.obj V,
          (f.R.map (𝟙 (f.L.obj SR))).hom.app V y = y := by
        intro y
        rw [f.R.map_id]
        rfl
      have hu : aRing = (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f).unit.app R) :=
        congrArg (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          (Adjunction.homEquiv_id (RingedToposMorphism.ringedInverseDirectAdjunction f) R)
      have h2 : (RingCat.Hom.hom (aRing.hom.app V)) r =
          (f.adj.unit.app SR).hom.app V r := by
        rw [hu]
        exact hid ((f.adj.unit.app SR).hom.app V r)
      have hE : ∀ y : (f.R.obj (f.L.obj SR)).obj.obj V,
          (f.R.map (e.inv : f.L.obj SR ⟶ f.L.obj SR)).hom.app V y = y := by
        intro y
        rw [h1]
        exact hid y
      exact (hE _).trans h2
    have hnatμ : μ f.R SRing (f.L.obj X) ≫ f.R.map w =
        (f.R.map e.inv ▷ f.R.obj (f.L.obj X)) ≫ μ f.R (f.L.obj SR) (f.L.obj X) :=
      (Functor.LaxMonoidal.μ_natural_left f.R e.inv (f.L.obj X)).symm
    have happN := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hnatμ) V)
      ((RingCat.Hom.hom (aRing.hom.app V)) r, u x)
    refine Eq.trans ?_ happN.symm
    change _ = (ConcreteCategory.hom ((μ f.R (f.L.obj SR) (f.L.obj X)).hom.app V))
      ((f.R.map e.inv).hom.app V ((RingCat.Hom.hom (aRing.hom.app V)) r), u x)
    rw [hkey]

end CategoryTheory.Sheaf
