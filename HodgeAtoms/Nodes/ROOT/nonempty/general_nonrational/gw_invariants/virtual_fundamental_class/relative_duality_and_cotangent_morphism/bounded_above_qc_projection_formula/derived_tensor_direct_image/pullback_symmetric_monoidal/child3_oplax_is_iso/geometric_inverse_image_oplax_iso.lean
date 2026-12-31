module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.geometric_inverse_image_tensor_bilinear_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.geometric_inverse_image_tensor_comparison_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_tensor_pairing_hom_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w uA uD vA vD

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The transported pure-tensor pairing determines maps out of the inverse image of a tensor. -/
private theorem moduleInverseImageTransportedPairingHomInjective
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (f : GeometricMorphism J K)
    (M N : SheafOfModules.{w} (ringCatSheaf R))
    (P : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) :
    let B := (ringedInverseImage f).obj R
    let L := moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    Function.Injective (fun h : L.obj (M ⊗ N) ⟶ P =>
      (Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
        f.L.map (moduleTensorBilinearSheafMap R M N)) ≫ V.map h) := by
  intro B L U V p q hpq
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
  let G := moduleDirectImage φ₀
  let a : L ⊣ G := moduleInverseImageDirectImageAdjunction φ₀
  apply (a.homEquiv _ _).injective
  apply moduleTensorPairingHomInjective R
  have transpose (h : L.obj (M ⊗ N) ⟶ P) :
      f.adj.homEquiv (U.obj (M ⊗ N)) (V.obj P) (V.map h) =
        U.map (a.homEquiv _ _ h) := by
    refine (f.adj.homEquiv_unit _ _ _).trans ?_
    change U.map (a.unit.app (M ⊗ N)) ≫ U.map (G.map h) = U.map (a.homEquiv _ _ h)
    rw [← U.map_comp]
    exact congrArg U.map (a.homEquiv_unit _ _ _).symm
  let b := moduleTensorBilinearSheafMap R M N
  let μ := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N)
  let Fb := f.L.map b
  have heq : Fb ≫ V.map p = Fb ≫ V.map q := by
    apply (cancel_epi μ).mp
    have h : (μ ≫ Fb) ≫ V.map p = (μ ≫ Fb) ≫ V.map q := hpq
    exact (Category.assoc μ Fb (V.map p)).symm.trans
      (h.trans (Category.assoc μ Fb (V.map q)))
  change b ≫ U.map (a.homEquiv _ _ p) = b ≫ U.map (a.homEquiv _ _ q)
  have hp := f.adj.homEquiv_naturality_left b (V.map p)
  have hq := f.adj.homEquiv_naturality_left b (V.map q)
  have h := congrArg (f.adj.homEquiv (U.obj M ⊗ U.obj N) (V.obj P)) heq
  exact (congrArg (b ≫ ·) (transpose p).symm).trans
    (hp.symm.trans (h.trans (hq.trans (congrArg (b ≫ ·) (transpose q)))))

/-- Two maps are inverse when they exchange pairings that determine the relevant maps. -/
private theorem isIso_of_pairingFactorizations
    {A : Type uA} {D : Type uD} [Category.{vA} A] [Category.{vD} D] (V : A ⥤ D)
    {H : D} {X Y : A} (t : H ⟶ V.obj X) (b : H ⟶ V.obj Y)
    {d : X ⟶ Y} {g : Y ⟶ X}
    (hd : t ≫ V.map d = b) (hg : b ≫ V.map g = t)
    (ht : Function.Injective (fun h : X ⟶ X => t ≫ V.map h))
    (hb : Function.Injective (fun h : Y ⟶ Y => b ≫ V.map h)) :
    IsIso d := by
  refine ⟨g, ht ?_, hb ?_⟩
  · change t ≫ V.map (d ≫ g) = t ≫ V.map (𝟙 X)
    rw [V.map_comp, ← Category.assoc, hd, hg, V.map_id, Category.comp_id]
  · change b ≫ V.map (g ≫ d) = b ≫ V.map (𝟙 Y)
    rw [V.map_comp, ← Category.assoc, hg, hd, V.map_id, Category.comp_id]

/-- The mate tensor map has the inverse furnished by the transported pairing. -/
private theorem moduleInverseImageOplaxTensorIsIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K) :
    let B := (ringedInverseImage f).obj R
    let L := moduleInverseImage f R
    let φ₀ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
      { geometric := f, structureMap := 𝟙 _ }
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    letI := moduleDirectImageLaxMonoidal R B φ₀
    letI : L.OplaxMonoidal :=
      (moduleInverseImageDirectImageAdjunction φ₀).leftAdjointOplaxMonoidal
    ∀ (M N : SheafOfModules.{w} (ringCatSheaf R))
      (d : (moduleInverseImage f R).obj (M ⊗ N) ⟶
        (moduleInverseImage f R).obj M ⊗ (moduleInverseImage f R).obj N),
      d = Functor.OplaxMonoidal.δ (moduleInverseImage f R) M N → IsIso d := by
  dsimp only
  intro M N d hd
  let B := (ringedInverseImage f).obj R
  let L := moduleInverseImage f R
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let t := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
    f.L.map (moduleTensorBilinearSheafMap R M N)
  obtain ⟨g, hg⟩ := moduleInverseImageTensorBilinearFactors R f M N
  let b := moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)
  have comparison := moduleInverseImageTensorComparisonUnderlying R f M N d hd
  have hd' : t ≫ V.map d = b := comparison
  have hg' : b ≫ V.map g = t := hg
  exact isIso_of_pairingFactorizations V t b hd' hg'
    (moduleInverseImageTransportedPairingHomInjective R f M N _)
    (moduleTensorPairingHomInjective B)

/-- For the geometric part f of a ringed-topos morphism φ,
the oplax monoidal unit η and tensor comparison morphisms δ M N of the pure geometric inverse image
moduleInverseImage f R (mate of moduleDirectImageLaxMonoidal for the identity-structure morphism φ₀)
are isomorphisms. -/
@[blueprint "module_inverse_image_oplax_iso"]
theorem moduleInverseImageOplaxMonoidalIsIso
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let f := φ.geometric
    let φ₀ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
      { geometric := f, structureMap := 𝟙 _ }
    letI := moduleDirectImageLaxMonoidal R ((ringedInverseImage f).obj R) φ₀
    let a := moduleInverseImageDirectImageAdjunction φ₀
    letI : (moduleInverseImage f R).OplaxMonoidal :=
      a.leftAdjointOplaxMonoidal
    IsIso (Functor.OplaxMonoidal.η (moduleInverseImage f R)) ∧
      ∀ M N : SheafOfModules.{w} (ringCatSheaf R),
        IsIso (Functor.OplaxMonoidal.δ (moduleInverseImage f R) M N) := by
  refine ⟨?_, fun M N => moduleInverseImageOplaxTensorIsIso R (φ.geometric) M N _ rfl⟩
  let f := φ.geometric
  let φ₀ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
    { geometric := f, structureMap := 𝟙 _ }
  let B := (ringedInverseImage f).obj R
  let L := moduleInverseImage f R
  let G := moduleDirectImage φ₀
  let a : L ⊣ G := moduleInverseImageDirectImageAdjunction φ₀
  let : G.LaxMonoidal := moduleDirectImageLaxMonoidal R B φ₀
  let : L.OplaxMonoidal := a.leftAdjointOplaxMonoidal
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app R
  have hε : U.map (Functor.LaxMonoidal.ε G) =
      f.adj.homEquiv _ _ e.hom := by
    have h := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement f R B).1
      (𝟙 ((ringedInverseImage f).obj R))
    simp only [Functor.map_id] at h
    change (sheafCompose J (forget RingCat.{w})).map (moduleDirectImageRingMap φ₀) ≫
      (RingedToposMorphism.underlyingDirectImageIdentification f).inv.app B = _
    rw [moduleDirectImageRingMap_def φ₀]
    exact h
  have hη : V.map (Functor.OplaxMonoidal.η L) = e.hom := by
    change V.map ((a.homEquiv _ _).symm (Functor.LaxMonoidal.ε G)) = e.hom
    rw [Adjunction.homEquiv_counit]
    change f.L.map (U.map (Functor.LaxMonoidal.ε G)) ≫
      f.adj.counit.app _ = e.hom
    rw [hε]
    exact (f.adj.homEquiv _ _).symm_apply_apply e.hom
  have he : IsIso e.hom := e.isIso_hom
  exact (isIso_iff_of_reflects_iso _ V).mp (hη ▸ he)

end CategoryTheory.Sheaf
