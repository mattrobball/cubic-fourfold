module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

section DirectImageCoherence

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Every geometric 2-isomorphism has its direct-image isomorphism determined by adjoint
conjugation of its inverse-image isomorphism. -/
theorem geometricIso_beta_eq_conjugate {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f g : GeometricMorphism J K} (t : GeometricMorphism.Iso f g) :
    t.beta = conjugateIsoEquiv f.adj g.adj t.alpha.symm := by
  apply Iso.ext; apply NatTrans.ext; funext X
  have hc := congr_arg (fun η => η.app X) t.counit_compat
  change f.L.map (t.beta.hom.app X) ≫ t.alpha.hom.app (g.R.obj X) ≫ g.adj.counit.app X =
    f.adj.counit.app X at hc
  rw [← Category.assoc, t.alpha.hom.naturality, Category.assoc] at hc
  have hc' : g.L.map (t.beta.hom.app X) ≫ g.adj.counit.app X =
      t.alpha.inv.app (f.R.obj X) ≫ f.adj.counit.app X := by
    calc g.L.map (t.beta.hom.app X) ≫ g.adj.counit.app X
        = t.alpha.inv.app (f.R.obj X) ≫ t.alpha.hom.app (f.R.obj X) ≫
            g.L.map (t.beta.hom.app X) ≫ g.adj.counit.app X := by simp
      _ = t.alpha.inv.app (f.R.obj X) ≫ f.adj.counit.app X := by rw [hc]
  apply (g.adj.homEquiv (f.R.obj X) X).symm.injective
  change g.L.map (t.beta.hom.app X) ≫ g.adj.counit.app X =
    g.L.map ((conjugateEquiv f.adj g.adj t.alpha.inv).app X) ≫ g.adj.counit.app X
  exact hc'.trans (conjugateEquiv_counit f.adj g.adj t.alpha.inv X).symm

/-- The direct-image component of the ringed left unitor is the identity. -/
theorem ringedLeftUnitor_beta_inv_app {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) (X : Sheaf K (Type w)) :
    (RingedToposMorphism.leftUnitor f).toGeometricIso.beta.inv.app X = 𝟙 (f.geometric.R.obj X) := by
  have hb := geometricIso_beta_eq_conjugate (RingedToposMorphism.leftUnitor f).toGeometricIso
  have hinv : (RingedToposMorphism.leftUnitor f).toGeometricIso.beta.inv =
      conjugateEquiv f.geometric.adj
        (Adjunction.id.comp f.geometric.adj)
        (Functor.leftUnitor f.geometric.L).hom := by
    rw [hb]
    rfl
  rw [hinv]
  apply ((Adjunction.id.comp f.geometric.adj).homEquiv _ X).symm.injective
  change (𝟭 _ ⋙ f.geometric.L).map ((conjugateEquiv _ _ _).app X) ≫
      (Adjunction.id.comp f.geometric.adj).counit.app X =
    (𝟭 _ ⋙ f.geometric.L).map (𝟙 _) ≫
      (Adjunction.id.comp f.geometric.adj).counit.app X
  rw [conjugateEquiv_counit]
  simp [Adjunction.comp_counit]

/-- The direct-image component of the ringed right unitor is the identity. -/
theorem ringedRightUnitor_beta_inv_app {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) (X : Sheaf K (Type w)) :
    (RingedToposMorphism.rightUnitor f).toGeometricIso.beta.inv.app X = 𝟙 (f.geometric.R.obj X) := by
  have hb := geometricIso_beta_eq_conjugate (RingedToposMorphism.rightUnitor f).toGeometricIso
  have hinv : (RingedToposMorphism.rightUnitor f).toGeometricIso.beta.inv =
      conjugateEquiv f.geometric.adj
        (f.geometric.adj.comp Adjunction.id)
        (Functor.rightUnitor f.geometric.L).hom := by
    rw [hb, (RingedToposMorphism.rightUnitor_projections f).1]
    rfl
  rw [hinv]
  apply ((f.geometric.adj.comp Adjunction.id).homEquiv _ X).symm.injective
  change (f.geometric.L ⋙ 𝟭 _).map ((conjugateEquiv _ _ _).app X) ≫
      (f.geometric.adj.comp Adjunction.id).counit.app X =
    (f.geometric.L ⋙ 𝟭 _).map (𝟙 _) ≫
      (f.geometric.adj.comp Adjunction.id).counit.app X
  rw [conjugateEquiv_counit]
  simp [Adjunction.comp_counit]

/-- The direct-image component of the ringed associator is the identity. -/
theorem ringedAssociator_beta_inv_app {C D B E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {I : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U)
    (X : Sheaf I (Type w)) :
    (RingedToposMorphism.associator f g h).toGeometricIso.beta.inv.app X =
      𝟙 (f.geometric.R.obj (g.geometric.R.obj (h.geometric.R.obj X))) := by
  have hb := geometricIso_beta_eq_conjugate (RingedToposMorphism.associator f g h).toGeometricIso
  have hinv : (RingedToposMorphism.associator f g h).toGeometricIso.beta.inv =
      conjugateEquiv
        (f.geometric.adj.comp (g.geometric.adj.comp h.geometric.adj))
        ((f.geometric.adj.comp g.geometric.adj).comp h.geometric.adj)
        (Functor.associator f.geometric.L g.geometric.L h.geometric.L).hom := by
    rw [hb]; rfl
  rw [hinv]
  apply (((f.geometric.adj.comp g.geometric.adj).comp h.geometric.adj).homEquiv
    _ X).symm.injective
  change ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L).map
      ((conjugateEquiv _ _ _).app X) ≫
      ((f.geometric.adj.comp g.geometric.adj).comp h.geometric.adj).counit.app X =
    ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L).map (𝟙 _) ≫
      ((f.geometric.adj.comp g.geometric.adj).comp h.geometric.adj).counit.app X
  rw [conjugateEquiv_counit]
  simp [Adjunction.comp_counit]


/-- Applying `moduleDirectImage f` to the identity comparison leaves sections unchanged. The
section is typed through the direct image of the identity, so that Lean never compares the two
module structures on the same underlying sheaf. -/
theorem moduleDirectImage_map_idIso_apply {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf S)) (V : Cᵒᵖ)
    (x : (f.geometric.R.obj ((GeometricMorphism.id K).R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj M))).obj.obj V) :
    (((moduleDirectImage f).map ((moduleDirectImageIdIso S).hom.app M)).val.app V).hom x = x := by
  let X : Sheaf K (Type w) := (GeometricMorphism.id K).R.obj
    ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)
  let ψ₀ := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).map
      (X := (moduleDirectImage (RingedToposMorphism.id S)).obj M) (Y := (𝟭 _).obj M)
      ((moduleDirectImageIdIso S).hom.app M)
  let ψ : X ⟶ X := ψ₀
  have hunder : ψ = 𝟙 X := by
    apply InducedCategory.hom_ext; ext W y; rfl
  have hkey : ∀ y, (f.geometric.R.map ψ).hom.app V y = y := by
    intro y
    rw [hunder, f.geometric.R.map_id]; rfl
  exact hkey x

/-- Applying `moduleDirectImage f` to the composition comparison leaves sections unchanged. The
section is typed through the iterated direct image of the underlying sheaf, for the same reason. -/
theorem moduleDirectImage_map_compIso_apply {C D B E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {I : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U)
    (M : SheafOfModules.{w} (ringCatSheaf U)) (V : Cᵒᵖ)
    (x : (f.geometric.R.obj (g.geometric.R.obj (h.geometric.R.obj
      ((SheafOfModules.toSheaf (ringCatSheaf U) ⋙
        sheafCompose I (forget AddCommGrpCat.{w})).obj M)))).obj.obj V) :
    (((moduleDirectImage f).map ((moduleDirectImageCompIso g h).hom.app M)).val.app V).hom x =
      x := by
  let X : Sheaf K (Type w) := g.geometric.R.obj (h.geometric.R.obj
    ((SheafOfModules.toSheaf (ringCatSheaf U) ⋙ sheafCompose I (forget AddCommGrpCat.{w})).obj M))
  let ψ : X ⟶ X := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).map ((moduleDirectImageCompIso g h).hom.app M)
  have hunder : ψ = 𝟙 X := by
    apply InducedCategory.hom_ext; ext W y; rfl
  have hkey : ∀ y, (f.geometric.R.map ψ).hom.app V y = y := by
    intro y
    rw [hunder, f.geometric.R.map_id]; rfl
  exact hkey x

/-- Left unit coherence for the direct-image comparisons. -/
theorem moduleDirectImage_leftUnit {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    moduleDirectImageCompIso (RingedToposMorphism.id R) f =
      (Functor.isoWhiskerLeft (moduleDirectImage f) (moduleDirectImageIdIso R) ≪≫
          Functor.rightUnitor (moduleDirectImage f)) ≪≫
        moduleDirectImageTwoIso (RingedToposMorphism.leftUnitor f) := by
  apply Iso.ext; apply NatTrans.ext; funext M
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  change x = ((RingedToposMorphism.leftUnitor f).toGeometricIso.beta.inv.app XM).hom.app V x
  rw [ringedLeftUnitor_beta_inv_app]; rfl

/-- Right unit coherence for the direct-image comparisons. -/
theorem moduleDirectImage_rightUnit {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    moduleDirectImageCompIso f (RingedToposMorphism.id S) =
      (Functor.isoWhiskerRight (moduleDirectImageIdIso S) (moduleDirectImage f) ≪≫
          Functor.leftUnitor (moduleDirectImage f)) ≪≫
        moduleDirectImageTwoIso (RingedToposMorphism.rightUnitor f) := by
  apply Iso.ext; apply NatTrans.ext; funext M
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  change x = ((RingedToposMorphism.rightUnitor f).toGeometricIso.beta.inv.app XM).hom.app V
    ((((moduleDirectImage f).map ((moduleDirectImageIdIso S).hom.app M)).val.app V).hom x)
  rw [moduleDirectImage_map_idIso_apply, ringedRightUnitor_beta_inv_app]; rfl

/-- `moduleDirectImageTwoIso` sends the identity 2-morphism to the identity. -/
theorem moduleDirectImageTwoIso_refl {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    moduleDirectImageTwoIso (RingedToposMorphism.Iso.refl f) = Iso.refl _ := by
  apply Iso.ext; apply NatTrans.ext; funext M
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  have hb : (RingedToposMorphism.Iso.refl f).toGeometricIso.beta = Iso.refl f.geometric.R := by
    rw [(RingedToposMorphism.twoMorphismIdentity_projections f).2]
    apply Iso.ext
    exact conjugateEquiv_id f.geometric.adj
  change ((RingedToposMorphism.Iso.refl f).toGeometricIso.beta.inv.app _).hom.app V x = x
  rw [hb]; rfl

/-- `moduleDirectImageTwoIso` sends vertical composites to composites, in reverse order. -/
theorem moduleDirectImageTwoIso_trans {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g h : RingedToposMorphism R S}
    (a : RingedToposMorphism.Iso f g) (b : RingedToposMorphism.Iso g h) :
    moduleDirectImageTwoIso (RingedToposMorphism.Iso.trans a b) =
      moduleDirectImageTwoIso b ≪≫ moduleDirectImageTwoIso a := by
  apply Iso.ext; apply NatTrans.ext; funext M
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  have hb : (RingedToposMorphism.Iso.trans a b).toGeometricIso.beta = a.toGeometricIso.beta ≪≫ b.toGeometricIso.beta := by
    rw [geometricIso_beta_eq_conjugate, geometricIso_beta_eq_conjugate a.toGeometricIso,
      geometricIso_beta_eq_conjugate b.toGeometricIso, RingedToposMorphism.Iso.trans_alpha]
    apply Iso.ext
    exact (conjugateEquiv_comp f.geometric.adj g.geometric.adj h.geometric.adj
      a.toGeometricIso.alpha.inv b.toGeometricIso.alpha.inv).symm
  change ((RingedToposMorphism.Iso.trans a b).toGeometricIso.beta.inv.app _).hom.app V x =
    (a.toGeometricIso.beta.inv.app _).hom.app V ((b.toGeometricIso.beta.inv.app _).hom.app V x)
  rw [hb]; rfl

/-- Associativity of the direct-image composition comparisons against the ringed associator. -/
theorem moduleDirectImage_assoc {C D B E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {I : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U) :
    Functor.isoWhiskerLeft (moduleDirectImage h) (moduleDirectImageCompIso f g) ≪≫
        moduleDirectImageCompIso (RingedToposMorphism.comp f g) h =
      (Functor.associator (moduleDirectImage h) (moduleDirectImage g)
          (moduleDirectImage f)).symm ≪≫
        Functor.isoWhiskerRight (moduleDirectImageCompIso g h) (moduleDirectImage f) ≪≫
          (moduleDirectImageCompIso f (RingedToposMorphism.comp g h) ≪≫
            moduleDirectImageTwoIso (RingedToposMorphism.associator f g h)) := by
  apply Iso.ext; apply NatTrans.ext; funext M
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let XM := (SheafOfModules.toSheaf (ringCatSheaf U) ⋙
    sheafCompose I (forget AddCommGrpCat.{w})).obj M
  change x = ((RingedToposMorphism.associator f g h).toGeometricIso.beta.inv.app XM).hom.app V
    ((((moduleDirectImage f).map ((moduleDirectImageCompIso g h).hom.app M)).val.app V).hom x)
  rw [moduleDirectImage_map_compIso_apply, ringedAssociator_beta_inv_app]; rfl


/-- Naturality of `moduleDirectImageCompIso` in an invertible 2-morphism of either factor. -/
theorem moduleDirectImage_nat_coherence :
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f f' : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      (a : RingedToposMorphism.Iso f f')
      (c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
        (RingedToposMorphism.comp f' g)),
      c.toGeometricIso.alpha = Functor.isoWhiskerRight a.toGeometricIso.alpha g.geometric.L →
      moduleDirectImageCompIso f' g ≪≫ moduleDirectImageTwoIso c =
        Functor.isoWhiskerLeft (moduleDirectImage g) (moduleDirectImageTwoIso a) ≪≫
          moduleDirectImageCompIso f g) ∧
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g g' : RingedToposMorphism S T)
      (b : RingedToposMorphism.Iso g g')
      (c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
        (RingedToposMorphism.comp f g')),
      c.toGeometricIso.alpha = Functor.isoWhiskerLeft f.geometric.L b.toGeometricIso.alpha →
      moduleDirectImageCompIso f g' ≪≫ moduleDirectImageTwoIso c =
        Functor.isoWhiskerRight (moduleDirectImageTwoIso b) (moduleDirectImage f) ≪≫
          moduleDirectImageCompIso f g) := by
  refine ⟨?_, ?_⟩
  · intro C _ J D _ K B _ H R S T f f' g a c hα
    apply Iso.ext; apply NatTrans.ext; funext M
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have hb : c.toGeometricIso.beta.inv = Functor.whiskerLeft g.geometric.R a.toGeometricIso.beta.inv := by
      rw [geometricIso_beta_eq_conjugate c.toGeometricIso, geometricIso_beta_eq_conjugate a.toGeometricIso]
      change conjugateEquiv (f'.geometric.adj.comp g.geometric.adj)
          (f.geometric.adj.comp g.geometric.adj) c.toGeometricIso.alpha.hom =
        Functor.whiskerLeft g.geometric.R
          (conjugateEquiv f'.geometric.adj f.geometric.adj a.toGeometricIso.alpha.hom)
      rw [hα]
      exact conjugateEquiv_whiskerRight f'.geometric.adj f.geometric.adj g.geometric.adj
        a.toGeometricIso.alpha.hom
    change (c.toGeometricIso.beta.inv.app _).hom.app V x =
      (a.toGeometricIso.beta.inv.app (g.geometric.R.obj _)).hom.app V x
    rw [hb]; rfl
  · intro C _ J D _ K B _ H R S T f g g' b c hα
    apply Iso.ext; apply NatTrans.ext; funext M
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let XM := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose H (forget AddCommGrpCat.{w})).obj M
    have hb : c.toGeometricIso.beta.inv = Functor.whiskerRight b.toGeometricIso.beta.inv f.geometric.R := by
      rw [geometricIso_beta_eq_conjugate c.toGeometricIso, geometricIso_beta_eq_conjugate b.toGeometricIso]
      change conjugateEquiv (f.geometric.adj.comp g'.geometric.adj)
          (f.geometric.adj.comp g.geometric.adj) c.toGeometricIso.alpha.hom =
        Functor.whiskerRight
          (conjugateEquiv g'.geometric.adj g.geometric.adj b.toGeometricIso.alpha.hom) f.geometric.R
      rw [hα]
      exact conjugateEquiv_whiskerLeft g'.geometric.adj g.geometric.adj f.geometric.adj
        b.toGeometricIso.alpha.hom
    have hunder : (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map ((moduleDirectImageTwoIso b).hom.app M) =
        b.toGeometricIso.beta.inv.app XM := by
      apply InducedCategory.hom_ext; ext W y; rfl
    have hmap : (((moduleDirectImage f).map ((moduleDirectImageTwoIso b).hom.app M)).val.app V).hom
        x = (f.geometric.R.map (b.toGeometricIso.beta.inv.app XM)).hom.app V x :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
          (congrArg f.geometric.R.map hunder)) V) x
    change (c.toGeometricIso.beta.inv.app XM).hom.app V x =
      (((moduleDirectImage f).map ((moduleDirectImageTwoIso b).hom.app M)).val.app V).hom x
    rw [hmap, hb]; rfl

end DirectImageCoherence

/-- Component naturality of the inverse-image composition comparison in an invertible
2-morphism of the first factor. Write `F`, `F'` and `G` for the ring-sheaf inverse images
of `f`, `f'` and `g`, and `f.L`, `f'.L` and `g.L` for their set-sheaf inverse images.
Let `Q` be a sheaf of commutative rings on `K` and `N` one on `H`. For `t_A : F A ⟶ F' A`
the component at `A` of the inverse-image two-morphism comparison of `t` and
`m : F' A ⟶ Q`, `n : G Q ⟶ N`, let `u` be the invertible geometric 2-morphism
`GeometricMorphism.comp f g ≅ GeometricMorphism.comp f' g` obtained via
`geometricIsoFromInverseImage` by whiskering `t.alpha` on the right by `g.L`, and let `u_A`
be its inverse-image two-morphism comparison at `A`. Then `u_A` followed by the composition
comparison for `f'` and `g` at `A`, then `G.map m`, then `n`, equals the composition
comparison for `f` and `g` at `A`, followed by `G.map (t_A ≫ m)`, then `n`. -/
private theorem inverseImageCompositionComparison_nat_iso_left
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {f f' : GeometricMorphism J K} {g : GeometricMorphism K H}
    {Q : Sheaf K CommRingCat.{w}} {N : Sheaf H CommRingCat.{w}}
    (t : GeometricMorphism.Iso f f') (A : Sheaf J CommRingCat.{w})
    (m : (ringedInverseImage f').obj A ⟶ Q)
    (n : (ringedInverseImage g).obj Q ⟶ N) :
    (RingedToposMorphism.inverseImageTwoMorphismComparison
      (RingedToposMorphism.geometricIsoFromInverseImage
        (Functor.isoWhiskerRight t.alpha g.L))).hom.app A ≫
      (RingedToposMorphism.inverseImageCompositionComparison f' g).hom.app A ≫
        (ringedInverseImage g).map m ≫ n =
    ((RingedToposMorphism.inverseImageCompositionComparison f g).hom.app A ≫
        (ringedInverseImage g).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app A ≫ m)) ≫ n := by
  have hsquare : ∀ A : Sheaf J CommRingCat.{w},
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage
          (f := GeometricMorphism.comp f g) (g := GeometricMorphism.comp f' g)
          (Functor.isoWhiskerRight t.alpha g.L))).hom.app A ≫
        (RingedToposMorphism.inverseImageCompositionComparison f' g).hom.app A =
      (RingedToposMorphism.inverseImageCompositionComparison f g).hom.app A ≫
        (ringedInverseImage g).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app A) :=
    RingedToposMorphism.inverseImageCompositionComparison_whiskerRight t
  simp only [← Category.assoc]
  rw [hsquare A]
  simp only [Category.assoc, Functor.map_comp]

/-- Component naturality of the inverse-image composition comparison in an invertible
2-morphism of the second factor. Write `F`, `G` and `G'` for the ring-sheaf inverse images
of `f`, `g` and `g'`, and `f.L`, `g.L` and `g'.L` for their set-sheaf inverse images.
Let `Q` be a sheaf of commutative rings on `K` and `N` one on `H`. For
`m : F A ⟶ Q` and `n : G' Q ⟶ N`, let `v` be the invertible geometric 2-morphism
`GeometricMorphism.comp f g ≅ GeometricMorphism.comp f g'` obtained via
`geometricIsoFromInverseImage` by whiskering `b.alpha` on the left by `f.L`, and let `v_A`
be its inverse-image two-morphism comparison at `A`. Then `v_A` followed by the composition
comparison for `f` and `g'` at `A`, then `G'.map m`, then `n`, equals the composition
comparison for `f` and `g` at `A`, followed by `G.map m`, then the inverse-image
two-morphism comparison of `b` at `Q`, then `n`. -/
private theorem inverseImageCompositionComparison_nat_iso_right
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {f : GeometricMorphism J K} {g g' : GeometricMorphism K H}
    {Q : Sheaf K CommRingCat.{w}} {N : Sheaf H CommRingCat.{w}}
    (b : GeometricMorphism.Iso g g') (A : Sheaf J CommRingCat.{w})
    (m : (ringedInverseImage f).obj A ⟶ Q)
    (n : (ringedInverseImage g').obj Q ⟶ N) :
    (RingedToposMorphism.inverseImageTwoMorphismComparison
      (RingedToposMorphism.geometricIsoFromInverseImage
        (Functor.isoWhiskerLeft f.L b.alpha))).hom.app A ≫
      (RingedToposMorphism.inverseImageCompositionComparison f g').hom.app A ≫
        (ringedInverseImage g').map m ≫ n =
    ((RingedToposMorphism.inverseImageCompositionComparison f g).hom.app A ≫
        (ringedInverseImage g).map m ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison b).hom.app Q) ≫ n := by
  have hsquare : ∀ A : Sheaf J CommRingCat.{w},
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage
          (f := GeometricMorphism.comp f g) (g := GeometricMorphism.comp f g')
          (Functor.isoWhiskerLeft f.L b.alpha))).hom.app A ≫
        (RingedToposMorphism.inverseImageCompositionComparison f g').hom.app A =
      (RingedToposMorphism.inverseImageCompositionComparison f g).hom.app A ≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison b).hom.app
          ((ringedInverseImage f).obj A) :=
    RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft b
  simp only [← Category.assoc]
  rw [hsquare A]
  simp only [Category.assoc]
  rw [← Category.assoc ((RingedToposMorphism.inverseImageTwoMorphismComparison b).hom.app
    ((ringedInverseImage f).obj A)) ((ringedInverseImage g').map m) n]
  rw [← (RingedToposMorphism.inverseImageTwoMorphismComparison b).hom.naturality m]
  simp only [Category.assoc]

/-- Ring-compatible invertible 2-morphisms of either factor admit ring-compatible
whiskerings between the corresponding composite ringed-topos morphisms. -/
private theorem modulePullbackCompWhiskerExists :
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f f' : RingedToposMorphism R S) (g : RingedToposMorphism S T)
      (a : RingedToposMorphism.Iso f f'),
      ∃ c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
        (RingedToposMorphism.comp f' g),
        c.toGeometricIso.alpha = Functor.isoWhiskerRight a.toGeometricIso.alpha g.geometric.L) ∧
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
      {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      {T : Sheaf H CommRingCat.{w}}
      (f : RingedToposMorphism R S) (g g' : RingedToposMorphism S T)
      (b : RingedToposMorphism.Iso g g'),
      ∃ c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
        (RingedToposMorphism.comp f g'),
        c.toGeometricIso.alpha = Functor.isoWhiskerLeft f.geometric.L b.toGeometricIso.alpha) := by
  constructor
  · intro C _ J D _ K B _ H R S T f f' g a
    refine ⟨RingedToposMorphism.Iso.mk
      (RingedToposMorphism.geometricIsoFromInverseImage
        (Functor.isoWhiskerRight a.toGeometricIso.alpha g.geometric.L)) ?_, rfl⟩
    dsimp only [RingedToposMorphism.comp]
    rw [← a.structureMap_compat]
    rw [inverseImageCompositionComparison_nat_iso_left]
    rw [Category.assoc]
  · intro C _ J D _ K B _ H R S T f g g' b
    refine ⟨RingedToposMorphism.Iso.mk
      (RingedToposMorphism.geometricIsoFromInverseImage
        (Functor.isoWhiskerLeft f.geometric.L b.toGeometricIso.alpha)) ?_, rfl⟩
    dsimp only [RingedToposMorphism.comp]
    rw [inverseImageCompositionComparison_nat_iso_right]
    simp only [Category.assoc]
    rw [b.structureMap_compat]

/-- Pseudofunctoriality of the ordinary module pullback `φ^*` along ringed-topos
morphisms: the canonical identity, composition and invertible-2-morphism comparison
isomorphisms `modulePullbackIdIso`, `modulePullbackCompIso` and `modulePullbackTwoIso`
The identity comparison is the mate of `(moduleDirectImageIdIso R).symm`, while the
composition and 2-morphism comparisons are the mates of `moduleDirectImageCompIso f g` and
`moduleDirectImageTwoIso a`, respectively, through `modulePullbackDirectImageAdjunction`.
They satisfy: the 2-morphism comparison sends identities and vertical composites to identities
and composites; associativity (against the ringed associator); left and right unit coherence
(against the ringed unitors); and naturality of the composition isomorphism in invertible
2-morphisms of either factor. For each factor 2-morphism, a compatible ringed 2-morphism between
the composites exists with the corresponding geometric whiskered inverse-image component, and
the composition square holds for that 2-morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence"]
theorem modulePullback_coherence :
      -- the 2-morphism comparison preserves identities and vertical composites
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S),
        modulePullbackTwoIso (RingedToposMorphism.Iso.refl f) = Iso.refl _) ∧
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f g h : RingedToposMorphism R S}
        (a : RingedToposMorphism.Iso f g) (b : RingedToposMorphism.Iso g h),
        modulePullbackTwoIso (RingedToposMorphism.Iso.trans a b) = modulePullbackTwoIso a ≪≫ modulePullbackTwoIso b) ∧
      -- associativity against the ringed associator
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}
        [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        (h : RingedToposMorphism T U),
        modulePullbackTwoIso (RingedToposMorphism.associator f g h) ≪≫
            modulePullbackCompIso f (RingedToposMorphism.comp g h) ≪≫
            Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackCompIso g h) =
          modulePullbackCompIso (RingedToposMorphism.comp f g) h ≪≫
            Functor.isoWhiskerRight (modulePullbackCompIso f g) (modulePullback T U h) ≪≫
            Functor.associator (modulePullback R S f) (modulePullback S T g)
              (modulePullback T U h)) ∧
      -- left and right unit coherence against the ringed unitors
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S),
        modulePullbackCompIso (RingedToposMorphism.id R) f ≪≫
            Functor.isoWhiskerRight (modulePullbackIdIso R) (modulePullback R S f) ≪≫
            Functor.leftUnitor (modulePullback R S f) =
          modulePullbackTwoIso (RingedToposMorphism.leftUnitor f) ∧
        modulePullbackCompIso f (RingedToposMorphism.id S) ≪≫
            Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackIdIso S) ≪≫
            Functor.rightUnitor (modulePullback R S f) =
          modulePullbackTwoIso (RingedToposMorphism.rightUnitor f)) ∧
      -- naturality of the composition isomorphism, with existence of the ring-compatible whiskerings
      (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f f' : RingedToposMorphism R S) (g g' : RingedToposMorphism S T),
        (∀ (a : RingedToposMorphism.Iso f f'),
          ∃ c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
            (RingedToposMorphism.comp f' g),
            c.toGeometricIso.alpha = Functor.isoWhiskerRight a.toGeometricIso.alpha g.geometric.L ∧
            modulePullbackTwoIso c ≪≫ modulePullbackCompIso f' g =
              modulePullbackCompIso f g ≪≫ Functor.isoWhiskerRight (modulePullbackTwoIso a) (modulePullback S T g)) ∧
        (∀ (b : RingedToposMorphism.Iso g g'),
          ∃ c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
            (RingedToposMorphism.comp f g'),
            c.toGeometricIso.alpha = Functor.isoWhiskerLeft f.geometric.L b.toGeometricIso.alpha ∧
            modulePullbackTwoIso c ≪≫ modulePullbackCompIso f g' =
              modulePullbackCompIso f g ≪≫ Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackTwoIso b))) := by
  -- Abstract mate lemmas (reused from earlier attempt grok-1113-dovl's module_pullback_mate_assoc.lean)
  have hConjRefl : ∀ {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D]
      {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G),
      (conjugateIsoEquiv adj adj).symm (Iso.refl G) = Iso.refl F := by
    intro _ _ _ _ _ _ adj; ext; simp [conjugateEquiv_symm_id]
  have hConjTrans : ∀ {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D]
      {F G H : C ⥤ D} {RF RG RH : D ⥤ C}
      (adjF : F ⊣ RF) (adjG : G ⊣ RG) (adjH : H ⊣ RH)
      (α : RG ≅ RF) (β : RH ≅ RG),
      (conjugateIsoEquiv adjG adjF).symm α ≪≫ (conjugateIsoEquiv adjH adjG).symm β =
        (conjugateIsoEquiv adjH adjF).symm (β ≪≫ α) := by
    intro _ _ _ _ _ _ _ _ _ _ adjF adjG adjH α β; ext; simp [conjugateEquiv_symm_comp]
  have hConjInv : ∀ {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D]
      {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
      (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : R₁ ≅ R₂),
      (conjugateIsoEquiv adj₂ adj₁).symm e.symm =
        ((conjugateIsoEquiv adj₁ adj₂).symm e).symm := by
    intro _ _ _ _ _ _ _ _ adj₁ adj₂ e; ext; simp [conjugateIsoEquiv]
  have hCompConj : ∀ {C₀ C₁ C₂ : Type (w + 1)} [Category.{w} C₀] [Category.{w} C₁] [Category.{w} C₂]
      {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₀₂ F₀₂' : C₀ ⥤ C₂}
      {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ G₂₀' : C₂ ⥤ C₀}
      (adj₀₁ : F₀₁ ⊣ G₁₀) (adj₁₂ : F₁₂ ⊣ G₂₁) (adj₀₂ : F₀₂ ⊣ G₂₀) (adj₀₂' : F₀₂' ⊣ G₂₀')
      (e : G₂₁ ⋙ G₁₀ ≅ G₂₀) (δ : G₂₀ ≅ G₂₀'),
      Adjunction.leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂' (e ≪≫ δ) =
        Adjunction.leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂ e ≪≫
          (conjugateIsoEquiv adj₀₂' adj₀₂).symm δ.symm := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj₀₁ adj₁₂ adj₀₂ adj₀₂' e δ
    ext; simp [Adjunction.leftAdjointCompIso, conjugateIsoEquiv, conjugateEquiv_symm_comp]
  have hAssocMate : ∀ {C₀ C₁ C₂ C₃ : Type (w + 1)} [Category.{w} C₀] [Category.{w} C₁]
      [Category.{w} C₂] [Category.{w} C₃]
      {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
      {F₀₂ : C₀ ⥤ C₂} {F₁₃ : C₁ ⥤ C₃} {F₀₃ F₀₃' : C₀ ⥤ C₃}
      {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₃₂ : C₃ ⥤ C₂}
      {G₂₀ : C₂ ⥤ C₀} {G₃₁ : C₃ ⥤ C₁} {G₃₀ G₃₀' : C₃ ⥤ C₀}
      (adj₀₁ : F₀₁ ⊣ G₁₀) (adj₁₂ : F₁₂ ⊣ G₂₁) (adj₂₃ : F₂₃ ⊣ G₃₂)
      (adj₀₂ : F₀₂ ⊣ G₂₀) (adj₁₃ : F₁₃ ⊣ G₃₁)
      (adj₀₃ : F₀₃ ⊣ G₃₀) (adj₀₃' : F₀₃' ⊣ G₃₀')
      (e₀₁₂ : G₂₁ ⋙ G₁₀ ≅ G₂₀) (e₁₂₃ : G₃₂ ⋙ G₂₁ ≅ G₃₁)
      (e₀₁₃ : G₃₁ ⋙ G₁₀ ≅ G₃₀') (e₀₂₃ : G₃₂ ⋙ G₂₀ ≅ G₃₀)
      (δ : G₃₀' ≅ G₃₀),
      Functor.isoWhiskerLeft G₃₂ e₀₁₂ ≪≫ e₀₂₃ =
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁₂₃ _ ≪≫ (e₀₁₃ ≪≫ δ) →
      (conjugateIsoEquiv adj₀₃' adj₀₃).symm δ ≪≫
          (Adjunction.leftAdjointCompIso adj₀₁ adj₁₃ adj₀₃' e₀₁₃).symm ≪≫
          Functor.isoWhiskerLeft _ (Adjunction.leftAdjointCompIso adj₁₂ adj₂₃ adj₁₃ e₁₂₃).symm =
        (Adjunction.leftAdjointCompIso adj₀₂ adj₂₃ adj₀₃ e₀₂₃).symm ≪≫
          Functor.isoWhiskerRight (Adjunction.leftAdjointCompIso adj₀₁ adj₁₂ adj₀₂ e₀₁₂).symm _ ≪≫
            Functor.associator _ _ _ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      adj₀₁ adj₁₂ adj₂₃ adj₀₂ adj₁₃ adj₀₃ adj₀₃' e₀₁₂ e₁₂₃ e₀₁₃ e₀₂₃ δ h
    have hmate := Adjunction.leftAdjointCompIso_assoc adj₀₁ adj₁₂ adj₂₃ adj₀₂ adj₁₃ adj₀₃
      e₀₁₂ e₁₂₃ (e₀₁₃ ≪≫ δ) e₀₂₃ h
    have hcomp := hCompConj adj₀₁ adj₁₃ adj₀₃' adj₀₃ e₀₁₃ δ
    rw [hcomp, hConjInv] at hmate
    have hmate' := congr_arg Iso.symm hmate
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Functor.isoWhiskerLeft_symm,
      Functor.isoWhiskerRight_symm, Iso.trans_assoc] at hmate'
    simpa [Iso.trans_assoc] using hmate'
  have hUnitLMate : ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      {FId : A ⥤ A} {Ff Fcomp : A ⥤ B} {GId : A ⥤ A} {Gf Gcomp : B ⥤ A}
      (adjId : FId ⊣ GId) (adjF : Ff ⊣ Gf) (adjComp : Fcomp ⊣ Gcomp)
      (eId : GId ≅ 𝟭 _) (δ : Gf ≅ Gcomp) (eComp : Gf ⋙ GId ≅ Gcomp),
      eComp = (Functor.isoWhiskerLeft Gf eId ≪≫ Functor.rightUnitor Gf) ≪≫ δ →
      (Adjunction.leftAdjointCompIso adjId adjF adjComp eComp).symm ≪≫
          Functor.isoWhiskerRight (Adjunction.leftAdjointIdIso adjId eId) Ff ≪≫
          Functor.leftUnitor Ff =
        (conjugateIsoEquiv adjF adjComp).symm δ := by
    intro _ _ _ _ _ Ff _ _ Gf _ adjId adjF adjComp eId δ eComp h
    subst h
    set e0 := Functor.isoWhiskerLeft Gf eId ≪≫ Functor.rightUnitor Gf
    have hunit := Adjunction.leftAdjointCompIso_id_comp adjId adjF e0 eId rfl
    have hcomp := hCompConj adjId adjF adjF adjComp e0 δ
    have hL :
        Adjunction.leftAdjointCompIso adjId adjF adjComp (e0 ≪≫ δ) =
          (Functor.isoWhiskerRight (Adjunction.leftAdjointIdIso adjId eId) Ff ≪≫
              Functor.leftUnitor Ff) ≪≫
            ((conjugateIsoEquiv adjF adjComp).symm δ).symm := by
      rw [hcomp, hunit, hConjInv]
    have hsym := congr_arg Iso.symm hL
    simp only [Iso.trans_symm, Iso.symm_symm_eq] at hsym
    rw [hsym]; simp
  have hUnitRMate : ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      {Ff Fcomp : A ⥤ B} {FId : B ⥤ B} {Gf Gcomp : B ⥤ A} {GId : B ⥤ B}
      (adjF : Ff ⊣ Gf) (adjId : FId ⊣ GId) (adjComp : Fcomp ⊣ Gcomp)
      (eId : GId ≅ 𝟭 _) (δ : Gf ≅ Gcomp) (eComp : GId ⋙ Gf ≅ Gcomp),
      eComp = (Functor.isoWhiskerRight eId Gf ≪≫ Functor.leftUnitor Gf) ≪≫ δ →
      (Adjunction.leftAdjointCompIso adjF adjId adjComp eComp).symm ≪≫
          Functor.isoWhiskerLeft Ff (Adjunction.leftAdjointIdIso adjId eId) ≪≫
          Functor.rightUnitor Ff =
        (conjugateIsoEquiv adjF adjComp).symm δ := by
    intro _ _ _ _ Ff _ _ Gf _ _ adjF adjId adjComp eId δ eComp h
    subst h
    set e0 := Functor.isoWhiskerRight eId Gf ≪≫ Functor.leftUnitor Gf
    have hunit := Adjunction.leftAdjointCompIso_comp_id adjF adjId e0 eId rfl
    have hcomp := hCompConj adjF adjId adjF adjComp e0 δ
    have hL :
        Adjunction.leftAdjointCompIso adjF adjId adjComp (e0 ≪≫ δ) =
          (Functor.isoWhiskerLeft Ff (Adjunction.leftAdjointIdIso adjId eId) ≪≫
              Functor.rightUnitor Ff) ≪≫
            ((conjugateIsoEquiv adjF adjComp).symm δ).symm := by
      rw [hcomp, hunit, hConjInv]
    have hsym := congr_arg Iso.symm hL
    simp only [Iso.trans_symm, Iso.symm_symm_eq] at hsym
    rw [hsym]; simp
  have hNatLMate : ∀ {A B C : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} C]
      {F F' : A ⥤ B} {G : B ⥤ C}
      {RF RF' : B ⥤ A} {RG : C ⥤ B}
      {Fc Fc' : A ⥤ C} {RFc RFc' : C ⥤ A}
      (adjF : F ⊣ RF) (adjF' : F' ⊣ RF') (adjG : G ⊣ RG)
      (adjC : Fc ⊣ RFc) (adjC' : Fc' ⊣ RFc')
      (e : RG ⋙ RF ≅ RFc) (e' : RG ⋙ RF' ≅ RFc')
      (δF : RF' ≅ RF) (δC : RFc' ≅ RFc),
      e' ≪≫ δC = Functor.isoWhiskerLeft RG δF ≪≫ e →
      (conjugateIsoEquiv adjC' adjC).symm δC ≪≫
          (Adjunction.leftAdjointCompIso adjF' adjG adjC' e').symm =
        (Adjunction.leftAdjointCompIso adjF adjG adjC e).symm ≪≫
          Functor.isoWhiskerRight ((conjugateIsoEquiv adjF' adjF).symm δF) G := by
    intro _ _ _ _ _ _ _ _ G _ _ RG _ _ _ _ adjF adjF' adjG adjC adjC' e e' δF δC h
    have h' : e' = (Functor.isoWhiskerLeft RG δF ≪≫ e) ≪≫ δC.symm := by
      have h2 := congr_arg (fun i => i ≪≫ δC.symm) h
      simpa [Iso.trans_assoc] using h2
    subst h'
    have hcomp := hCompConj adjF' adjG adjC adjC'
      (Functor.isoWhiskerLeft RG δF ≪≫ e) δC.symm
    have hsym := congr_arg Iso.symm hcomp
    simp only [Iso.trans_symm, Iso.symm_symm_eq] at hsym
    rw [hsym, Iso.self_symm_id_assoc]
    apply Iso.ext
    have hmate :
        (conjugateEquiv (adjF'.comp adjG) (adjF.comp adjG)).symm
            (Functor.whiskerLeft RG δF.hom) =
          Functor.whiskerRight ((conjugateIsoEquiv adjF' adjF).symm δF).hom G := by
      simp only [conjugateIsoEquiv_symm_apply_hom]
      rw [Equiv.symm_apply_eq]
      simpa [Equiv.apply_symm_apply] using
        (conjugateEquiv_whiskerRight adjF' adjF adjG ((conjugateEquiv adjF' adjF).symm δF.hom)).symm
    simp only [Adjunction.leftAdjointCompIso, Iso.symm_hom, conjugateIsoEquiv_symm_apply_inv,
      Iso.symm_inv, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    rw [← hmate, conjugateEquiv_symm_comp]
  have hNatRMate : ∀ {A B C : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} C]
      {F : A ⥤ B} {G G' : B ⥤ C}
      {RF : B ⥤ A} {RG RG' : C ⥤ B}
      {Fc Fc' : A ⥤ C} {RFc RFc' : C ⥤ A}
      (adjF : F ⊣ RF) (adjG : G ⊣ RG) (adjG' : G' ⊣ RG')
      (adjC : Fc ⊣ RFc) (adjC' : Fc' ⊣ RFc')
      (e : RG ⋙ RF ≅ RFc) (e' : RG' ⋙ RF ≅ RFc')
      (δG : RG' ≅ RG) (δC : RFc' ≅ RFc),
      e' ≪≫ δC = Functor.isoWhiskerRight δG RF ≪≫ e →
      (conjugateIsoEquiv adjC' adjC).symm δC ≪≫
          (Adjunction.leftAdjointCompIso adjF adjG' adjC' e').symm =
        (Adjunction.leftAdjointCompIso adjF adjG adjC e).symm ≪≫
          Functor.isoWhiskerLeft F ((conjugateIsoEquiv adjG' adjG).symm δG) := by
    intro _ _ _ _ _ _ F _ _ RF _ _ _ _ _ _ adjF adjG adjG' adjC adjC' e e' δG δC h
    have h' : e' = (Functor.isoWhiskerRight δG RF ≪≫ e) ≪≫ δC.symm := by
      have h2 := congr_arg (fun i => i ≪≫ δC.symm) h
      simpa [Iso.trans_assoc] using h2
    subst h'
    have hcomp := hCompConj adjF adjG' adjC adjC'
      (Functor.isoWhiskerRight δG RF ≪≫ e) δC.symm
    have hsym := congr_arg Iso.symm hcomp
    simp only [Iso.trans_symm, Iso.symm_symm_eq] at hsym
    rw [hsym, Iso.self_symm_id_assoc]
    apply Iso.ext
    have hmate :
        (conjugateEquiv (adjF.comp adjG') (adjF.comp adjG)).symm
            (Functor.whiskerRight δG.hom RF) =
          Functor.whiskerLeft F ((conjugateIsoEquiv adjG' adjG).symm δG).hom := by
      simp only [conjugateIsoEquiv_symm_apply_hom]
      rw [Equiv.symm_apply_eq]
      simpa [Equiv.apply_symm_apply] using
        (conjugateEquiv_whiskerLeft adjG' adjG adjF ((conjugateEquiv adjG' adjG).symm δG.hom)).symm
    simp only [Adjunction.leftAdjointCompIso, Iso.symm_hom, conjugateIsoEquiv_symm_apply_inv,
      Iso.symm_inv, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    rw [← hmate, conjugateEquiv_symm_comp]
  simp only [modulePullbackTwoIso_def, modulePullbackCompIso_def, modulePullbackIdIso_def]
  refine ⟨?twoRefl, ?twoTrans, ?assoc, ?units, ?nat⟩
  · intro C _ J _ D _ K _ _ _ R S f
    rw [moduleDirectImageTwoIso_refl f]
    exact hConjRefl (modulePullbackDirectImageAdjunction R S f)
  · intro C _ J _ D _ K _ _ _ R S f g h a b
    rw [moduleDirectImageTwoIso_trans a b]
    exact (hConjTrans
      (modulePullbackDirectImageAdjunction R S f) (modulePullbackDirectImageAdjunction R S g)
      (modulePullbackDirectImageAdjunction R S h) (moduleDirectImageTwoIso a)
      (moduleDirectImageTwoIso b)).symm
  · intro C _ J _ D _ K _ _ _ B _ H _ _ _ E _ I _ _ _ R S T U f g h
    exact hAssocMate
      (modulePullbackDirectImageAdjunction R S f) (modulePullbackDirectImageAdjunction S T g)
      (modulePullbackDirectImageAdjunction T U h)
      (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
      (modulePullbackDirectImageAdjunction S U (RingedToposMorphism.comp g h))
      (modulePullbackDirectImageAdjunction R U
        (RingedToposMorphism.comp (RingedToposMorphism.comp f g) h))
      (modulePullbackDirectImageAdjunction R U
        (RingedToposMorphism.comp f (RingedToposMorphism.comp g h)))
      (moduleDirectImageCompIso f g) (moduleDirectImageCompIso g h)
      (moduleDirectImageCompIso f (RingedToposMorphism.comp g h))
      (moduleDirectImageCompIso (RingedToposMorphism.comp f g) h)
      (moduleDirectImageTwoIso (RingedToposMorphism.associator f g h))
      (moduleDirectImage_assoc f g h)
  · intro C _ J _ _ _ D _ K _ _ _ R S f
    refine ⟨?_, ?_⟩
    · exact hUnitLMate
        (modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R))
        (modulePullbackDirectImageAdjunction R S f)
        (modulePullbackDirectImageAdjunction R S
          (RingedToposMorphism.comp (RingedToposMorphism.id R) f))
        (moduleDirectImageIdIso R) (moduleDirectImageTwoIso (RingedToposMorphism.leftUnitor f))
        (moduleDirectImageCompIso (RingedToposMorphism.id R) f)
        (moduleDirectImage_leftUnit f)
    · exact hUnitRMate
        (modulePullbackDirectImageAdjunction R S f)
        (modulePullbackDirectImageAdjunction S S (RingedToposMorphism.id S))
        (modulePullbackDirectImageAdjunction R S
          (RingedToposMorphism.comp f (RingedToposMorphism.id S)))
        (moduleDirectImageIdIso S) (moduleDirectImageTwoIso (RingedToposMorphism.rightUnitor f))
        (moduleDirectImageCompIso f (RingedToposMorphism.id S))
        (moduleDirectImage_rightUnit f)
  · intro C _ J _ D _ K _ _ _ B _ H _ _ _ R S T f f' g g'
    refine ⟨?_, ?_⟩
    · intro a
      obtain ⟨c, hα⟩ := modulePullbackCompWhiskerExists.1 f f' g a
      refine ⟨c, hα, ?_⟩
      exact hNatLMate
        (modulePullbackDirectImageAdjunction R S f) (modulePullbackDirectImageAdjunction R S f')
        (modulePullbackDirectImageAdjunction S T g)
        (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
        (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f' g))
        (moduleDirectImageCompIso f g) (moduleDirectImageCompIso f' g)
        (moduleDirectImageTwoIso a) (moduleDirectImageTwoIso c)
        (moduleDirectImage_nat_coherence.1 f f' g a c hα)
    · intro b
      obtain ⟨c, hα⟩ := modulePullbackCompWhiskerExists.2 f g g' b
      refine ⟨c, hα, ?_⟩
      exact hNatRMate
        (modulePullbackDirectImageAdjunction R S f)
        (modulePullbackDirectImageAdjunction S T g) (modulePullbackDirectImageAdjunction S T g')
        (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
        (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g'))
        (moduleDirectImageCompIso f g) (moduleDirectImageCompIso f g')
        (moduleDirectImageTwoIso b) (moduleDirectImageTwoIso c)
        (moduleDirectImage_nat_coherence.2 f g g' b c hα)

end CategoryTheory.Sheaf

end
