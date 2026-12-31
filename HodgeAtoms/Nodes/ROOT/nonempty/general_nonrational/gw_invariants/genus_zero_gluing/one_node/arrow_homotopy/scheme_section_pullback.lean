module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Helper: global section of the structure presheaf on a stack `R` pulled back from a
global section `t` of a scheme `A` along a morphism `f : R ⟶ schemeStack A`. -/
def dmSchemeSection {A : Scheme.{u}} {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A)) :
    (structurePresheaf R.toSchPseudofunctor ⋙ forget CommRingCat).sections where
  val U :=
    ⟨fun j =>
      (Scheme.Γ.map
        ((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as.op)
        t,
      by
        intro j j' h
        have key : ((f.app ⟨j'.1⟩).toFunctor.obj
            ((U.unop.v.app ⟨j'.1⟩).toFunctor.obj (ULift.up (Discrete.mk j'.2)))).down.as =
            h.1.unop ≫ ((f.app ⟨j.1⟩).toFunctor.obj
              ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as := by
          have h1 := ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.naturality U.unop.v h.1.toLoc)).app
              (ULift.up (Discrete.mk j.2))).hom
          have h2 := ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.naturality f h.1.toLoc)).app
              ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).hom
          have h3 := (f.app ⟨j'.1⟩).toFunctor.map h1
          have heq : ((f.app ⟨j'.1⟩).toFunctor.obj
              ((U.unop.v.app ⟨j'.1⟩).toFunctor.obj
                (ULift.up (Discrete.mk (U.unop.V.obj.map h.1 j.2))))).down.as =
              h.1.unop ≫ ((f.app ⟨j.1⟩).toFunctor.obj
                ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
            Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from h3 ≫ h2)
          rw [← h.2]
          exact heq
        change (Scheme.Γ.map h.1)
          ((Scheme.Γ.map
            ((f.app ⟨j.1⟩).toFunctor.obj
              ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as.op)
            t) =
          (Scheme.Γ.map
            ((f.app ⟨j'.1⟩).toFunctor.obj
              ((U.unop.v.app ⟨j'.1⟩).toFunctor.obj (ULift.up (Discrete.mk j'.2)))).down.as.op)
            t
        exact (congrArg (fun m => (Scheme.Γ.map m.op) t) key).symm ▸ by
          rw [op_comp, Functor.map_comp]; rfl⟩
  property := by
    intro U U' g
    apply Subtype.ext
    funext j
    have hmor := (f.app ⟨j.1⟩).toFunctor.map (EtaleSiteHom.α g.unop j.1 j.2).hom
    have key : ((f.app ⟨j.1⟩).toFunctor.obj
        ((U'.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
      ((f.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk (g.unop.φ.hom.app j.1 j.2))))).down.as :=
      Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from hmor)
    change (((structurePresheaf R.toSchPseudofunctor).map g).hom _).1 j = _
    rw [structurePresheaf_map_hom]
    refine (globalFunctionsMap_apply_val _ _ _).trans ?_
    dsimp only [NatTrans.mapElements]
    rw [key]

/-- Endomorphism of the structure module `𝒪_R` given by multiplication by the pullback of
a global section `t` of a scheme `A` along `f : R ⟶ schemeStack A`. -/
def dmSchemeSectionEndo {A : Scheme.{u}} {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A)) :
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)) :=
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let b := dmSchemeSection f t
  let e := toSheafify J P
  (SheafOfModules.unit F).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk
      (fun U => e.app U (b.val U))
      (fun {_ _} g => by
        change (F.obj.map g) (e.app _ (b.val _)) = e.app _ (b.val _)
        rw [← b.property g]
        exact (ConcreteCategory.congr_hom (e.naturality g) (b.val _)).symm))

/-- The value of `dmSchemeSectionEndo f t` on an étale chart is the sheafification of the
pulled-back section. -/
theorem dmSchemeSectionEndo_unitHomEquiv_val {A : Scheme.{u}} {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A))
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ) :
    ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor))).unitHomEquiv
      (dmSchemeSectionEndo f t)).val U =
      (toSheafify (etaleTopology R.toSchPseudofunctor) (structurePresheaf R.toSchPseudofunctor)).app U
        ((dmSchemeSection f t).val U) := by
  unfold dmSchemeSectionEndo
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

attribute [local irreducible] dmSchemeSectionEndo

/-- Pure monoidal lemma: for any strong monoidal functor `F` and endomorphisms `σ : 𝟙_C ⟶ 𝟙_C`,
`τ : 𝟙_D ⟶ 𝟙_D` compatible with `εIso F`, `F` sends scalar multiplication by `σ` to scalar
multiplication by `τ`. -/
theorem sectionPullbackMonoidal_map_scalarMul {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]
    {σ : 𝟙_ C ⟶ 𝟙_ C} {τ : 𝟙_ D ⟶ 𝟙_ D}
    (hστ : F.map σ ≫ Functor.OplaxMonoidal.η F = Functor.OplaxMonoidal.η F ≫ τ)
    (A : C) :
    F.map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) =
      (λ_ (F.obj A)).inv ≫ (τ ▷ F.obj A) ≫ (λ_ (F.obj A)).hom := by
  have hτ : τ = Functor.LaxMonoidal.ε F ≫ F.map σ ≫ Functor.OplaxMonoidal.η F := by
    rw [hστ, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
  let θ : 𝟙_ D ⊗ F.obj A ≅ F.obj (𝟙_ C ⊗ A) :=
    whiskerRightIso (Functor.Monoidal.εIso F) (F.obj A) ≪≫ Functor.Monoidal.μIso F (𝟙_ C) A
  have hlu : (λ_ (F.obj A)).hom = θ.hom ≫ F.map (λ_ A).hom := by
    simp [θ, Category.assoc]
  have hlu_inv : (λ_ (F.obj A)).inv = F.map (λ_ A).inv ≫ θ.inv := by
    rw [← cancel_mono (λ_ (F.obj A)).hom, Iso.inv_hom_id, hlu, Category.assoc,
      ← Category.assoc θ.inv, Iso.inv_hom_id, Category.id_comp, ← F.map_comp,
      Iso.inv_hom_id, F.map_id]
  have hcomm : (τ ▷ F.obj A) ≫ θ.hom = θ.hom ≫ F.map (σ ▷ A) := by
    rw [hτ]
    dsimp [θ]
    simp only [whiskerRightIso_hom, Functor.Monoidal.εIso_hom, comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (Functor.OplaxMonoidal.η F ▷ F.obj A), ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
    rw [Functor.LaxMonoidal.μ_natural_left]
  rw [hlu_inv, hlu, Category.assoc, ← Category.assoc (τ ▷ F.obj A), hcomm]
  simp only [Category.assoc, ← Category.assoc θ.inv, Iso.inv_hom_id, Category.id_comp,
    ← F.map_comp]

/-- Abstract adjunction lemma: if `a : F ⊣ G` with `G.LaxMonoidal` induces a strong monoidal
structure on `F` via `ofOplaxMonoidal`, and `σ ≫ ε G = ε G ≫ G.map τ`, then `F` maps scalar
multiplication by `σ` to scalar multiplication by `τ`. -/
theorem sectionPullbackAdjMonoidal_map_scalarMul {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [G.LaxMonoidal]
    (hηIso : letI : F.OplaxMonoidal := a.leftAdjointOplaxMonoidal
      IsIso (Functor.OplaxMonoidal.η F))
    (hδIso : letI : F.OplaxMonoidal := a.leftAdjointOplaxMonoidal
      ∀ X Y, IsIso (Functor.OplaxMonoidal.δ F X Y))
    {σ : 𝟙_ C ⟶ 𝟙_ C} {τ : 𝟙_ D ⟶ 𝟙_ D}
    (h : σ ≫ Functor.LaxMonoidal.ε G = Functor.LaxMonoidal.ε G ≫ G.map τ)
    (A : C) :
    F.map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) =
      (λ_ (F.obj A)).inv ≫ (τ ▷ F.obj A) ≫ (λ_ (F.obj A)).hom := by
  let : F.OplaxMonoidal := a.leftAdjointOplaxMonoidal
  have : IsIso (Functor.OplaxMonoidal.η F) := hηIso
  have : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ F X Y) := hδIso
  let : F.Monoidal := Functor.Monoidal.ofOplaxMonoidal F
  have hστ : F.map σ ≫ Functor.OplaxMonoidal.η F = Functor.OplaxMonoidal.η F ≫ τ := by
    apply (a.homEquiv (𝟙_ C) (𝟙_ D)).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]
    exact h
  exact sectionPullbackMonoidal_map_scalarMul F hστ A

/-- Abstract version for a general ringed-topos morphism `φ`: if `σ` and `τ` intertwine
`moduleDirectImageLaxMonoidalEpsilon φ`, then `modulePullback R S φ` sends scalar multiplication
by `σ` to scalar multiplication by `τ`. -/
theorem sectionPullbackModulePullback_map_scalarMul_of_directImage
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    {σ : 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))}
    {τ : 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)) ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S))}
    (h : σ ≫ Sheaf.moduleDirectImageLaxMonoidalEpsilon φ =
      Sheaf.moduleDirectImageLaxMonoidalEpsilon φ ≫ (Sheaf.moduleDirectImage φ).map τ)
    (A : SheafOfModules.{u + 1} (ringCatSheaf R)) :
    (Sheaf.modulePullback R S φ).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) =
      (λ_ ((Sheaf.modulePullback R S φ).obj A)).inv ≫
        (τ ▷ (Sheaf.modulePullback R S φ).obj A) ≫
        (λ_ ((Sheaf.modulePullback R S φ).obj A)).hom := by
  let := Sheaf.moduleDirectImageLaxMonoidal R S φ
  exact sectionPullbackAdjMonoidal_map_scalarMul (Sheaf.modulePullbackDirectImageAdjunction R S φ)
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).1
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).2
    h A

/-- If `σ : 𝒪_Z ⟶ 𝒪_Z` and `τ : 𝒪_Y ⟶ 𝒪_Y` intertwine `moduleDirectImageLaxMonoidalEpsilon`,
then `dmModulePullback u` maps scalar multiplication by `σ` to scalar multiplication by `τ`. -/
theorem sectionPullbackDmModulePullback_map_scalarMul_of_directImage
    {Y Z : StackInGroupoids.{u}} (u : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    {σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    {τ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (h : σ ≫ Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism u hZ hY) =
      Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism u hZ hY) ≫
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism u hZ hY)).map τ)
    (A : DifferentialStackModules Z) :
    (dmModulePullback u hZ hY).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) =
      (λ_ ((dmModulePullback u hZ hY).obj A)).inv ≫
        (τ ▷ (dmModulePullback u hZ hY).obj A) ≫
        (λ_ ((dmModulePullback u hZ hY).obj A)).hom := by
  rw [dmModulePullback_def]
  exact sectionPullbackModulePullback_map_scalarMul_of_directImage
    (structureSheafCommRing Z.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism u hZ hY) h A

/-- Helper: `structureSheafRingMap` applied to a sheafified presheaf section gives `sectionwiseValue`. -/
theorem sectionPullbackStructureSheafRingMap_toSheafify_app
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : globalFunctions V.V.obj) :
    ((structureSheafRingMap g hX hX').hom.app (op V))
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      sectionwiseValue g hX hX' V s := by
  let J := etaleTopology X.toSchPseudofunctor
  let P := structurePresheaf X.toSchPseudofunctor
  let T := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
    (structureSheafCommRing X'.toSchPseudofunctor)
  have h1 : (((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P T)
      (structureSheafRingMap g hX hX')).app (op V) s = sectionwiseValue g hX hX' V s :=
    congrArg (fun m => (m.app (op V)) s)
      (((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv P T).apply_symm_apply _)
  have hu := congrArg (fun m => (m.app (op V)) s)
    ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv_unit
      (X := P) (Y := T) (structureSheafRingMap g hX hX'))
  exact hu.symm.trans h1

/-- Evaluating `moduleDirectImageLaxMonoidalEpsilon` for an induced étale ringed-topos morphism
recovers `structureSheafRingMap`. -/
theorem sectionPullbackEtaleModuleDirectImageEps_app
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj V) :
    ((Sheaf.moduleDirectImageLaxMonoidalEpsilon
      (inducedEtaleRingedToposMorphism g hX hX')).val.app V) x =
      ((structureSheafRingMap g hX hX').hom.app V) x := by
  change ((Sheaf.moduleDirectImageRingMap
    (inducedEtaleRingedToposMorphism g hX hX')).hom.app V) x = _
  rw [Sheaf.moduleDirectImageRingMap_def]
  dsimp only [inducedEtaleRingedToposMorphism]
  rw [Equiv.apply_symm_apply]
  rfl

/-- Abstract criterion for unit endomorphisms `σ` on `X` and `τ` on `X'` coming from compatible
presheaf sections `bX` and `bX'` to intertwine `moduleDirectImageLaxMonoidalEpsilon`. -/
theorem sectionPullbackEtaleDirectImageUnitEqOfSectionwise
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (τ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (bX : ∀ V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ, globalFunctions V.unop.V.obj)
    (bX' : ∀ W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ, globalFunctions W.unop.V.obj)
    (hσ : ∀ V, ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).unitHomEquiv σ).val V =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app V (bX V))
    (hτ : ∀ W, ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))).unitHomEquiv τ).val W =
      (toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app W (bX' W))
    (hcompat : ∀ (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
      (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W),
      globalFunctionsMap p.1.hom (bX V) = bX' W) :
    σ ≫ Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') =
      Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') ≫
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map τ := by
  apply (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
    (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))).unitHomEquiv).injective
  apply PresheafOfModules.sections_ext
  intro V
  change ((Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')).val.app V)
      (((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).unitHomEquiv σ).val V) =
    (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map τ).val.app V)
      (((Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')).val.app V)
        (1 : (structureSheafCommRing X.toSchPseudofunctor).obj.obj V))
  rw [hσ V, sectionPullbackEtaleModuleDirectImageEps_app g hX hX' V,
    sectionPullbackEtaleModuleDirectImageEps_app g hX hX' V,
    sectionPullbackStructureSheafRingMap_toSheafify_app g hX hX' V.unop (bX V)]
  have h1_one : ((structureSheafRingMap g hX hX').hom.app V) 1 =
      sectionwiseValue g hX hX' V.unop 1 := by
    have hto1 : (1 : (structureSheafCommRing X.toSchPseudofunctor).obj.obj V) =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app V 1 :=
      (map_one ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app V).hom).symm
    rw [hto1]
    exact sectionPullbackStructureSheafRingMap_toSheafify_app g hX hX' V.unop 1
  rw [h1_one]
  apply Sheaf.hom_ext
  ext W p
  change ((toSheafify (etaleTopology X'.toSchPseudofunctor)
      (structurePresheaf X'.toSchPseudofunctor)).app W)
      (globalFunctionsMap p.1.hom (bX V)) =
    (τ.val.app W) (((toSheafify (etaleTopology X'.toSchPseudofunctor)
      (structurePresheaf X'.toSchPseudofunctor)).app W)
      (globalFunctionsMap p.1.hom 1))
  have hgf1 : globalFunctionsMap p.1.hom (1 : globalFunctions V.unop.V.obj) = 1 := by
    apply Subtype.ext
    funext j
    exact globalFunctionsMap_apply_val p.1.hom 1 j
  rw [hgf1, map_one ((toSheafify (etaleTopology X'.toSchPseudofunctor)
    (structurePresheaf X'.toSchPseudofunctor)).app W).hom]
  change _ = ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))).unitHomEquiv τ).val W
  rw [hτ W, hcompat V W p]

/-- On any scheme point of a section pair `p : u_g(V)(W)`, the map to a scheme stack `schemeStack A`
evaluated at `V.v (p.1 j)` equals the composite `g ≫ f` evaluated at `W.v j`. -/
theorem sectionPullbackSchemeStackPtEqOfSectionPair {A : Scheme.{u}}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack A))
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W)
    (j : W.unop.V.obj.Elements) :
    ((f.app ⟨j.1⟩).toFunctor.obj
      ((V.unop.v.app ⟨j.1⟩).toFunctor.obj
        (ULift.up (Discrete.mk (p.1.hom.app j.1 j.2))))).down.as =
    (((Pseudofunctor.StrongTrans.vcomp g f).app ⟨j.1⟩).toFunctor.obj
      ((W.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as := by
  have hmor := (f.app ⟨j.1⟩).toFunctor.map
    ((p.2.hom.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)))
  exact Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from hmor)

/-- Section-pair compatibility of `dmSchemeSection` along a morphism `g : X' ⟶ X`. -/
theorem dmSchemeSection_compat {A : Scheme.{u}}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A))
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W) :
    globalFunctionsMap p.1.hom ((dmSchemeSection f t).val V) =
      (dmSchemeSection (Pseudofunctor.StrongTrans.vcomp g f) t).val W := by
  apply Subtype.ext
  funext j
  rw [globalFunctionsMap_apply_val]
  dsimp only [NatTrans.mapElements, dmSchemeSection]
  exact (fun s => congrArg (fun m : j.1.unop ⟶ A =>
    (Scheme.Γ.map m.op) s) (sectionPullbackSchemeStackPtEqOfSectionPair g hX hX' f V W p j))
    t

/-- General direct-image unit compatibility for `dmSchemeSectionEndo`: for any morphism `g : X' ⟶ X`
of Deligne–Mumford stacks and any morphism `f : X ⟶ schemeStack A`, `dmSchemeSectionEndo f t`
and `dmSchemeSectionEndo (g ≫ f) t` intertwine `moduleDirectImageLaxMonoidalEpsilon`. -/
theorem dmSchemeSectionEndo_directImage_eq {A : Scheme.{u}}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A)) :
    dmSchemeSectionEndo f t ≫
      Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') =
    Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') ≫
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
        (dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp g f) t) :=
  sectionPullbackEtaleDirectImageUnitEqOfSectionwise g hX hX'
    (dmSchemeSectionEndo f t)
    (dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp g f) t)
    (fun V => (dmSchemeSection f t).val V)
    (fun W => (dmSchemeSection (Pseudofunctor.StrongTrans.vcomp g f) t).val W)
    (dmSchemeSectionEndo_unitHomEquiv_val f t)
    (dmSchemeSectionEndo_unitHomEquiv_val (Pseudofunctor.StrongTrans.vcomp g f) t)
    (dmSchemeSection_compat g hX hX' f t)

/-- Pulling back scalar multiplication by a scheme-section endomorphism along any morphism of
stacks gives scalar multiplication by the section endomorphism of the composite. -/
theorem dmModulePullback_map_dmSchemeSectionEndo {A : Scheme.{u}}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A)) (N : DifferentialStackModules X) :
    (dmModulePullback g hX hX').map
        ((λ_ N).inv ≫ (dmSchemeSectionEndo f t ▷ N) ≫ (λ_ N).hom) =
      (λ_ ((dmModulePullback g hX hX').obj N)).inv ≫
        (dmSchemeSectionEndo (Pseudofunctor.StrongTrans.vcomp g f) t ▷
          (dmModulePullback g hX hX').obj N) ≫
        (λ_ ((dmModulePullback g hX hX').obj N)).hom :=
  sectionPullbackDmModulePullback_map_scalarMul_of_directImage g hX hX'
    (dmSchemeSectionEndo_directImage_eq g hX hX' f t) N

/-- If the pullback of a scheme section along every scheme point of every étale chart is
the unit, then the associated section endomorphism is the identity. -/
theorem dmSchemeSectionEndo_eq_one_of_pullback {A : Scheme.{u}}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A))
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        t = 1) :
    dmSchemeSectionEndo f t = 𝟙 _ := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  have h1 : ((SheafOfModules.unit F).unitHomEquiv (𝟙 _)).val U =
      (1 : F.obj.obj U) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe]
    rfl
  rw [h1, dmSchemeSectionEndo_unitHomEquiv_val f t U]
  rw [← map_one ((toSheafify J P).app U).hom]
  congr 1
  apply Subtype.ext
  funext j
  change (Scheme.Γ.map
    (((f.app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
    t = 1
  exact h U j

/-- If the pullback of a scheme section along every scheme point of every étale chart is
zero, then the associated section endomorphism is zero. -/
theorem dmSchemeSectionEndo_eq_zero_of_pullback {A : Scheme.{u}}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack A))
    (t : Scheme.Γ.obj (Opposite.op A))
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        t = 0) :
    dmSchemeSectionEndo f t = 0 := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  have h0 : ((SheafOfModules.unit F).unitHomEquiv (0 : _ ⟶ _)).val U =
      (0 : F.obj.obj U) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe]
    rfl
  rw [h0, dmSchemeSectionEndo_unitHomEquiv_val f t U]
  rw [← map_zero ((toSheafify J P).app U).hom]
  congr 1
  apply Subtype.ext
  funext j
  change (Scheme.Γ.map
    (((f.app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
    t = 0
  exact h U j

/-- Isomorphic morphisms to a scheme stack give equal section endomorphisms. -/
theorem dmSchemeSectionEndo_eq_of_iso {A : Scheme.{u}} {R : StackInGroupoids.{u}}
    {φ ψ : R.toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor} (e : φ ≅ ψ)
    (t : Scheme.Γ.obj (Opposite.op A)) :
    dmSchemeSectionEndo φ t = dmSchemeSectionEndo ψ t := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [dmSchemeSectionEndo_unitHomEquiv_val φ t U,
    dmSchemeSectionEndo_unitHomEquiv_val ψ t U]
  congr 1
  apply Subtype.ext
  funext j
  have hpt : ((φ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
      ((ψ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
    Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
      (e.hom.as.app ⟨j.1⟩).toNatTrans.app
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))
  change (Scheme.Γ.map
      (((φ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op) t =
    (Scheme.Γ.map
      (((ψ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op) t
  rw [hpt]

/-- Morphisms to a scheme stack with equal scheme maps at every chart point give equal
section endomorphisms. -/
theorem dmSchemeSectionEndo_eq_of_pt_eq {A : Scheme.{u}} {R : StackInGroupoids.{u}}
    {φ ψ : StackInGroupoids.Hom R (schemeStack A)}
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      ((φ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
      ((ψ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as)
    (t : Scheme.Γ.obj (Opposite.op A)) :
    dmSchemeSectionEndo φ t = dmSchemeSectionEndo ψ t := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [dmSchemeSectionEndo_unitHomEquiv_val φ t U,
    dmSchemeSectionEndo_unitHomEquiv_val ψ t U]
  congr 1
  apply Subtype.ext
  funext j
  change (Scheme.Γ.map
      (((φ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op) t =
    (Scheme.Γ.map
      (((ψ.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op) t
  rw [h U j]

/-- The scheme map at a chart point of a composite with `schemeStackMap φ` is the chart
point's scheme map followed by `φ`. -/
theorem schemeStackMap_vcomp_pt_down_as {B A : Scheme.{u}} (φ : B ⟶ A)
    {R : StackInGroupoids.{u}} (h : StackInGroupoids.Hom R (schemeStack B))
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
    (j : U.unop.V.obj.Elements) :
    (((Pseudofunctor.StrongTrans.vcomp h (schemeStackMap φ)).app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
    (((h.app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as ≫ φ) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    ((schemeStackMap φ).app ⟨j.1⟩).toFunctor.map (𝟙 _))

end HodgeAtoms.Stack
