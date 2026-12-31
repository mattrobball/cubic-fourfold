module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.ringed_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

/-! # A retraction on a pulled back sheaf of relative differentials -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "EtaCompat" f:arg g:arg η:arg =>
  CategoryStruct.comp
    (CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric g)) _ _ (RingedToposMorphism.structureMap g)))
    (NatTrans.app (conjugateEquiv (GeometricMorphism.adj (RingedToposMorphism.geometric g))
      (GeometricMorphism.adj (RingedToposMorphism.geometric f)) η)
        (CategoryTheory.Functor.obj (sheafCompose _ (forget CommRingCat)) _)) =
    CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric f)) _ _ (RingedToposMorphism.structureMap f))

variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {A : Sheaf J CommRingCat.{u+1}} {B : Sheaf K CommRingCat.{u+1}}

/-- A map `T^* M ⟶ M` and a comparison `σ t ≅ T σ` give a map `t^* σ^* M ⟶ σ^* M`. If a
transformation `i` into `t` becomes, after `σ`, a transformation `k` into `T` whiskered by `σ`,
then the two induced maps correspond. -/
theorem exists_transported_action {σ : RingedToposMorphism B A} {T : RingedToposMorphism B B}
    {t : RingedToposMorphism A A} (e : RingedToposMorphism.Iso (σ.comp t) (T.comp σ))
    (M : SheafOfModules.{u+1} (ringCatSheaf B)) (F : (modulePullback B B T).obj M ⟶ M) :
    ∃ r : (modulePullback A A t).obj ((modulePullback B A σ).obj M) ⟶ (modulePullback B A σ).obj M,
      ∀ (i : (RingedToposMorphism.id A).geometric.L ⟶ t.geometric.L)
        (hi : EtaCompat (RingedToposMorphism.id A) t i)
        (g : RingedToposMorphism B B) (k : g.geometric.L ⟶ T.geometric.L)
        (hk : EtaCompat g T k)
        (c : (σ.comp (RingedToposMorphism.id A)).geometric.L ⟶ (g.comp σ).geometric.L)
        (hc : EtaCompat (σ.comp (RingedToposMorphism.id A)) (g.comp σ) c),
        (∀ X, i.app (σ.geometric.L.obj X) ≫ e.toGeometricIso.alpha.hom.app X =
          c.app X ≫ σ.geometric.L.map (k.app X)) →
        (modulePullbackCompIso σ (RingedToposMorphism.id A)).hom.app M ≫
          (modulePullbackMapOfEta i hi).app ((modulePullback B A σ).obj M) ≫ r =
        (modulePullbackMapOfEta c hc).app M ≫ (modulePullbackCompIso g σ).hom.app M ≫
          (modulePullback B A σ).map ((modulePullbackMapOfEta k hk).app M ≫ F) := by
  refine ⟨(modulePullbackCompIso σ t).inv.app M ≫ (modulePullbackTwoIso e).hom.app M ≫
    (modulePullbackCompIso T σ).hom.app M ≫ (modulePullback B A σ).map F, ?_⟩
  intro i hi g k hk c hc h
  let i' : (σ.comp (RingedToposMorphism.id A)).geometric.L ⟶ (σ.comp t).geometric.L :=
    Functor.whiskerLeft σ.geometric.L i
  have hi' : EtaCompat (σ.comp (RingedToposMorphism.id A)) (σ.comp t) i' :=
    ringedEtaCompat_whiskerLeft σ i hi
  let k' : (g.comp σ).geometric.L ⟶ (T.comp σ).geometric.L :=
    Functor.whiskerRight k σ.geometric.L
  have hk' : EtaCompat (g.comp σ) (T.comp σ) k' := ringedEtaCompat_whiskerRight g T σ k hk
  have hcell : i' ≫ e.toGeometricIso.alpha.hom = c ≫ k' := NatTrans.ext (funext h)
  have h₁ : (modulePullbackMapOfEta i' hi').app M ≫ (modulePullbackCompIso σ t).hom.app M =
      (modulePullbackCompIso σ (RingedToposMorphism.id A)).hom.app M ≫
        (modulePullbackMapOfEta i hi).app ((modulePullback B A σ).obj M) :=
    congrArg (fun q => q.app M) (modulePullbackCompIso_mapOfEta σ i hi)
  have h₂ := modulePullbackCompIso_mapOfEta_right σ k hk hk' M
  have h₃ : modulePullbackMapOfEta i' hi' ≫ (modulePullbackTwoIso e).hom =
      modulePullbackMapOfEta c hc ≫ modulePullbackMapOfEta k' hk' := by
    rw [modulePullbackTwoIso_hom_eq_mapOfEta, ← modulePullbackMapOfEta_comp,
      ← modulePullbackMapOfEta_comp]
    congr 1
  have h₃' : (modulePullbackMapOfEta i' hi').app M ≫ (modulePullbackTwoIso e).hom.app M =
      (modulePullbackMapOfEta c hc).app M ≫ (modulePullbackMapOfEta k' hk').app M :=
    congrArg (fun q => q.app M) h₃
  rw [← reassoc_of% h₁, Iso.hom_inv_id_app_assoc, reassoc_of% h₃', reassoc_of% h₂,
    Functor.map_comp]

/-- Let `q` be a morphism of ringed topoi with a section `σ`, and `T`, `t` compatible endomorphisms
of its source and target. If two transformations `i`, `j` from the identity to `t` become, after
`σ`, a transformation from the identity to `T` and one from the composite `σ q` to `T`, then on the
pullback along `σ` of the relative differentials of `q` there is a retraction of the map induced by
`i` which kills the map induced by `j`. -/
theorem exists_section_differential_retraction {q : RingedToposMorphism A B}
    {σ : RingedToposMorphism B A} {T : RingedToposMorphism B B} {t : RingedToposMorphism A A}
    (e₀ : RingedToposMorphism.Iso (q.comp T) (t.comp q))
    (e : RingedToposMorphism.Iso (σ.comp t) (T.comp σ))
    (s : RingedToposMorphism.Iso (q.comp σ) (RingedToposMorphism.id A))
    (ι : (RingedToposMorphism.id B).geometric.L ⟶ T.geometric.L)
    (hι : EtaCompat (RingedToposMorphism.id B) T ι)
    (κ : (σ.comp q).geometric.L ⟶ T.geometric.L) (hκ : EtaCompat (σ.comp q) T κ)
    (i j : (RingedToposMorphism.id A).geometric.L ⟶ t.geometric.L)
    (hi : EtaCompat (RingedToposMorphism.id A) t i) (hj : EtaCompat (RingedToposMorphism.id A) t j)
    (h₁ : ∀ X, i.app (σ.geometric.L.obj X) ≫ e.toGeometricIso.alpha.hom.app X =
      σ.geometric.L.map (ι.app X))
    (h₂ : ∀ X, j.app (σ.geometric.L.obj X) ≫ e.toGeometricIso.alpha.hom.app X =
      s.toGeometricIso.alpha.inv.app (σ.geometric.L.obj X) ≫ σ.geometric.L.map (κ.app X)) :
    let M := (modulePullback B A σ).obj (sheafDifferentialPair q.structureMap).1
    ∃ r : (modulePullback A A t).obj M ⟶ M,
      (modulePullbackMapOfEta i hi).app M ≫ r = (modulePullbackIdIso A).hom.app M ∧
      (modulePullbackMapOfEta j hj).app M ≫ r = 0 := by
  intro M
  obtain ⟨F, hF₁, hF₂⟩ := exists_differential_retraction e₀ σ ι hι κ hκ
  obtain ⟨r, hr⟩ := exists_transported_action e _ F
  refine ⟨r, ?_, ?_⟩
  · let R := RingedToposMorphism.rightUnitor σ
    let L := RingedToposMorphism.leftUnitor σ
    have hR : ∀ X, R.toGeometricIso.alpha.hom.app X = 𝟙 (σ.geometric.L.obj X) := fun X => by
      rw [(RingedToposMorphism.rightUnitor_projections σ).1]; rfl
    have hL : ∀ X, L.toGeometricIso.alpha.inv.app X = 𝟙 (σ.geometric.L.obj X) := fun X =>
      congrArg (fun z => z.inv.app X)
        (RingedToposMorphism.geometricIsoFromInverseImage_projections
          (f := GeometricMorphism.comp (GeometricMorphism.id K) σ.geometric) (g := σ.geometric)
          (Functor.leftUnitor σ.geometric.L)).1
    have h := hr i hi (RingedToposMorphism.id B) ι hι
      (R.toGeometricIso.alpha.hom ≫ L.toGeometricIso.alpha.inv)
      (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_hom R) (ringedEtaCompat_iso_inv L))
      (fun X => by
        rw [h₁ X, NatTrans.comp_app, hR X, hL X]
        exact ((Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.id_comp _))).symm)
    have hl : (modulePullbackCompIso (RingedToposMorphism.id B) σ).hom.app
          (sheafDifferentialPair q.structureMap).1 ≫
        (modulePullback B A σ).map ((modulePullbackIdIso B).hom.app _) =
        (modulePullbackTwoIso L).hom.app _ := by
      have hu := congrArg (fun z => z.hom.app (sheafDifferentialPair q.structureMap).1)
        (modulePullback_coherence.2.2.2.1 σ).1
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at hu
      exact hu
    have hr' : (modulePullbackCompIso σ (RingedToposMorphism.id A)).hom.app
          (sheafDifferentialPair q.structureMap).1 ≫ (modulePullbackIdIso A).hom.app M =
        (modulePullbackTwoIso R).hom.app _ := by
      have hu := congrArg (fun z => z.hom.app (sheafDifferentialPair q.structureMap).1)
        (modulePullback_coherence.2.2.2.1 σ).2
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at hu
      exact hu
    have hinv : modulePullbackMapOfEta L.toGeometricIso.alpha.inv (ringedEtaCompat_iso_inv L) ≫
        (modulePullbackTwoIso L).hom = 𝟙 _ := by
      rw [modulePullbackTwoIso_hom_eq_mapOfEta, ← modulePullbackMapOfEta_comp]
      exact modulePullbackMapOfEta_eq_id _ _ L.toGeometricIso.alpha.inv_hom_id
    have hinv' := congrArg (fun z => z.app (sheafDifferentialPair q.structureMap).1) hinv
    rw [hF₁, hl, modulePullbackMapOfEta_comp _ _ (ringedEtaCompat_iso_hom R)
      (ringedEtaCompat_iso_inv L), NatTrans.comp_app, Category.assoc] at h
    rw [← cancel_epi ((modulePullbackCompIso σ (RingedToposMorphism.id A)).hom.app _), h, hr',
      modulePullbackTwoIso_hom_eq_mapOfEta R]
    exact (congrArg (_ ≫ ·) hinv').trans (Category.comp_id _)
  · let c₁ : (σ.comp (RingedToposMorphism.id A)).geometric.L ⟶ (σ.comp (q.comp σ)).geometric.L :=
      Functor.whiskerLeft σ.geometric.L s.toGeometricIso.alpha.inv
    have hc₁ : EtaCompat (σ.comp (RingedToposMorphism.id A)) (σ.comp (q.comp σ)) c₁ :=
      ringedEtaCompat_whiskerLeft σ _ (ringedEtaCompat_iso_inv s)
    let a := (RingedToposMorphism.associator σ q σ).toGeometricIso.alpha.inv
    have ha : ∀ X, a.app X = 𝟙 (σ.geometric.L.obj (q.geometric.L.obj (σ.geometric.L.obj X))) :=
      fun X => congrArg (fun z => z.inv.app X)
        (RingedToposMorphism.geometricIsoFromInverseImage_projections
          (f := ((σ.comp q).comp σ).geometric) (g := (σ.comp (q.comp σ)).geometric)
          (Functor.associator σ.geometric.L q.geometric.L σ.geometric.L)).1
    have h := hr j hj (σ.comp q) κ hκ (c₁ ≫ a)
      (ringedEtaCompat_comp c₁ a hc₁ (ringedEtaCompat_iso_inv (RingedToposMorphism.associator σ q σ)))
      (fun X => by
        rw [h₂ X, NatTrans.comp_app, ha X]
        exact congrArg (· ≫ σ.geometric.L.map (κ.app X)) (Category.comp_id _).symm)
    have : (modulePullback B A σ).IsLeftAdjoint :=
      ⟨_, ⟨modulePullbackDirectImageAdjunction B A σ⟩⟩
    rw [hF₂, Functor.map_zero, Limits.comp_zero, Limits.comp_zero] at h
    rw [← cancel_epi ((modulePullbackCompIso σ (RingedToposMorphism.id A)).hom.app _), h,
      Limits.comp_zero]

end HodgeAtoms.Stack
