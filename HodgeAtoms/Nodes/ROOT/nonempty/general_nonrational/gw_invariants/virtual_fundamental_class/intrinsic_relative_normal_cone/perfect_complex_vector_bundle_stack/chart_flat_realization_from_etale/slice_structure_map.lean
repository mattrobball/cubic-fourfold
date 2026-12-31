module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe w

set_option backward.isDefEq.respectTransparency false in
/-- On underlying sheaves of sets, the adjoint of a map of sheaves of rings is its adjoint as a map
of sheaves of sets. -/
theorem forget_ringedInverseDirect_homEquiv {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (f : GeometricMorphism J K) (h : (Sheaf.ringedInverseImage f).obj R ⟶ T) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv R T h) =
      f.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
        ((sheafCompose K (forget CommRingCat.{w})).obj T)
        ((sheafCompose K (forget CommRingCat.{w})).map h) := by
  have hInv : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f).hom.app R =
      𝟙 (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) := by
    apply InducedCategory.hom_ext
    ext V x
    dsimp [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  have hDir : (Sheaf.RingedToposMorphism.underlyingDirectImageIdentification f).inv.app T =
      𝟙 (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj T)) := by
    apply InducedCategory.hom_ext
    ext V x
    dsimp [Sheaf.RingedToposMorphism.underlyingDirectImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  have hag := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement f R T).1 h
  rw [hDir, hInv] at hag
  erw [Category.comp_id, Category.id_comp] at hag
  exact hag

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {v : Sheaf.RingedToposMorphism R T} {U : C} {V : D}
  {chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
    (presheafToSheaf K (Type w)).obj (yoneda.obj V)}
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the slice morphism is the restriction of the structure map of the whole
morphism, through the two localizations. -/
theorem ChartSliceData.structureMap_square (dat : ChartSliceData R T v U V chartMap) :
    dat.square.toGeometricIso.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        dat.rFl.geometric.L.map
          ((sheafCompose K (forget CommRingCat.{w})).map v.structureMap :
            v.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶
              (sheafCompose K (forget CommRingCat.{w})).obj T) ≫
        dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) =
      dat.vA.geometric.L.map
          (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫
        ((sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.vA.structureMap :
          dat.vA.geometric.L.obj ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj
            (R.over U)) ⟶ (sheafCompose (K.over V) (forget CommRingCat.{w})).obj (T.over V)) := by
  have hUnderInv : ∀ {C' D' : Type w} [Category.{w} C'] [Category.{w} D']
      {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
      (f : GeometricMorphism J' K') (R' : Sheaf J' CommRingCat.{w}),
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification f).hom.app R' =
        𝟙 (f.L.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R')) := by
    intro C' D' _ _ J' K' f R'
    apply InducedCategory.hom_ext
    ext V x
    dsimp [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification,
      Sheaf.sheafCommRingEquivCommRingObj]
    rfl
  have hkEt0 : (sheafCompose (J.over U) (forget CommRingCat.{w})).map dat.rEt.structureMap =
      dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    have h := dat.hStructEt
    rw [hUnderInv dat.rEt.geometric R] at h
    exact (Category.id_comp _).trans h
  have hkFl0 : (sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.rFl.structureMap =
      dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) := by
    have h := dat.hStructFl
    rw [hUnderInv dat.rFl.geometric T] at h
    exact (Category.id_comp _).trans h
  have hInvTwo : ∀ {C' D' : Type w} [Category.{w} C'] [Category.{w} D']
      {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
      {f f' : GeometricMorphism J' K'} (t : GeometricMorphism.Iso f f')
      (R' : Sheaf J' CommRingCat.{w}),
      (sheafCompose K' (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R') =
        t.alpha.hom.app ((sheafCompose J' (forget CommRingCat.{w})).obj R') := by
    intro C' D' _ _ J' K' f f' t R'
    apply InducedCategory.hom_ext
    ext V x
    dsimp [Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison,
      Sheaf.sheafCommRingEquivCommRingObj, finiteProductCommRingObjectTransport]
    rfl
  have hInvComp : ∀ {C' D' B' : Type w} [Category.{w} C'] [Category.{w} D'] [Category.{w} B']
      {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'} {H' : GrothendieckTopology B'}
      (f : GeometricMorphism J' K') (g : GeometricMorphism K' H')
      (R' : Sheaf J' CommRingCat.{w}),
      (sheafCompose H' (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison f g).hom.app R') =
        𝟙 (g.L.obj (f.L.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R'))) := by
    intro C' D' B' _ _ _ J' K' H' f g R'
    have hmapid : g.L.map (𝟙 (f.L.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R'))) =
        𝟙 (g.L.obj (f.L.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R'))) :=
      g.L.map_id _
    apply InducedCategory.hom_ext
    ext V x
    change (g.L.map (𝟙 (f.L.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R')))).hom.app V x = x
    rw [hmapid]
    rfl
  have hRingInvMap : ∀ {C' D' : Type w} [Category.{w} C'] [Category.{w} D']
      {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
      {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
      (φ : Sheaf.RingedToposMorphism R' S') {B' : Type w} [Category.{w} B']
      {H' : GrothendieckTopology B'} (g : GeometricMorphism K' H'),
      (sheafCompose H' (forget CommRingCat.{w})).map
        ((Sheaf.ringedInverseImage g).map φ.structureMap) =
        g.L.map ((sheafCompose K' (forget CommRingCat.{w})).map φ.structureMap) := by
    intro C' D' _ _ J' K' R' S' φ B' _ H' g
    apply InducedCategory.hom_ext
    ext V x
    rfl
  have hexpand : ∀ {C' D' B' : Type w} [Category.{w} C'] [Category.{w} D'] [Category.{w} B']
      {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'} {H' : GrothendieckTopology B'}
      {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}} {T' : Sheaf H' CommRingCat.{w}}
      (φ : Sheaf.RingedToposMorphism R' S') (ψ : Sheaf.RingedToposMorphism S' T'),
      (Sheaf.RingedToposMorphism.comp φ ψ).structureMap =
        (Sheaf.RingedToposMorphism.inverseImageCompositionComparison φ.geometric
          ψ.geometric).hom.app R' ≫
          (Sheaf.ringedInverseImage ψ.geometric).map φ.structureMap ≫ ψ.structureMap := by
    intro C' D' B' _ _ _ J' K' H' R' S' T' φ ψ
    rfl
  have hsq := congrArg (sheafCompose (K.over V) (forget CommRingCat.{w})).map
    dat.square.structureMap_compat
  simp only [Functor.map_comp, hexpand, hInvTwo, hInvComp, hRingInvMap] at hsq
  rw [hkEt0, hkFl0] at hsq
  erw [Category.id_comp, Category.id_comp] at hsq
  exact hsq

end HodgeAtoms.Stack
