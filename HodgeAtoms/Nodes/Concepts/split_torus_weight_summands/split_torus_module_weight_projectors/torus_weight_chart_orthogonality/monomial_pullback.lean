module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import StacksFrontier.AlgebraicGeometry.GroupScheme.PointsOverBaseChange

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Helper: global section of the structure presheaf on a stack `R` pulled back from
`splitTorusMonomial S χ` along a morphism `f : R ⟶ schemeStack T.X.left`. -/
private def dmMonomialPresheafSection {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) :
    (structurePresheaf R.toSchPseudofunctor ⋙ forget CommRingCat).sections where
  val U :=
    ⟨fun j =>
      (Scheme.Γ.map
        ((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as.op)
        (splitTorusMonomial S χ),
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
            (splitTorusMonomial S χ)) =
          (Scheme.Γ.map
            ((f.app ⟨j'.1⟩).toFunctor.obj
              ((U.unop.v.app ⟨j'.1⟩).toFunctor.obj (ULift.up (Discrete.mk j'.2)))).down.as.op)
            (splitTorusMonomial S χ)
        exact (congrArg (fun m => (Scheme.Γ.map m.op) (splitTorusMonomial S χ)) key).symm ▸ by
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
`splitTorusMonomial S χ` along `f : R ⟶ schemeStack T.X.left`. -/
def dmMonomialEndo {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) :
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)) :=
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let b := dmMonomialPresheafSection f χ
  let e := toSheafify J P
  (SheafOfModules.unit F).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk
      (fun U => e.app U (b.val U))
      (fun {_ _} g => by
        change (F.obj.map g) (e.app _ (b.val _)) = e.app _ (b.val _)
        rw [← b.property g]
        exact (ConcreteCategory.congr_hom (e.naturality g) (b.val _)).symm))

private theorem dmMonomialEndo_unitHomEquiv_val {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ)
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ) :
    ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor))).unitHomEquiv
      (dmMonomialEndo f χ)).val U =
      (toSheafify (etaleTopology R.toSchPseudofunctor) (structurePresheaf R.toSchPseudofunctor)).app U
        ((dmMonomialPresheafSection f χ).val U) := by
  unfold dmMonomialEndo
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

attribute [local irreducible] dmMonomialEndo

/-- Character multiplicativity of `splitTorusMonomial S χ` on points of `splitTorusOver S (ULift (Fin r))`
over an arbitrary test scheme `V` over `S`. -/
theorem splitTorusMonomial_mul {S : Scheme.{u}} {r : ℕ} (χ : Fin r → ℤ)
    {V : Scheme.{u}} {f : V ⟶ S}
    (g₁ g₂ : Over.mk f ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X) :
    (Scheme.Γ.map (g₁ * g₂).left.op) (splitTorusMonomial S χ) =
      (Scheme.Γ.map g₁.left.op) (splitTorusMonomial S χ) *
        (Scheme.Γ.map g₂.left.op) (splitTorusMonomial S χ) := by
  let R := ULift.{u} ℤ
  let idx := ULift.{u} (Fin r)
  let Λ := TauCeti.SplitTorus.characterGroup idx
  let T₀ := TauCeti.SplitTorus.groupScheme R idx
  let b := specULiftZIsTerminal.from S
  let m : Λ := TauCeti.SplitTorus.weightCharacter (fun i : idx => χ i.down)
  let equiv := Stacks.CategoryTheory.Over.mapPullbackAdjHomMulEquiv b T₀ (Over.mk f)
  have hleft : ∀ g : Over.mk f ⟶ (splitTorusOver S idx).X,
      (equiv.symm g).left = g.left ≫ pullback.fst T₀.X.hom b := by
    intro g
    change ((Over.mapPullbackAdj b).homEquiv (Over.mk f) T₀.X |>.symm g).left = _
    rw [Adjunction.homEquiv_symm_apply]
    rfl
  have heval : ∀ p : (Over.map b).obj (Over.mk f) ⟶ T₀.X,
      (Scheme.Γ.map (p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)).op)
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv (MonoidAlgebra.single m 1)) =
        ((TauCeti.DiagonalizableGroup.schemePointsAlgΓMulEquiv Λ
          ((Over.map b).obj (Over.mk f)) p m).val : Γ(V, ⊤)) := by
    intro p
    rw [TauCeti.DiagonalizableGroup.schemePointsAlgΓMulEquiv_apply_coe]
    have hcomp := TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv_symm_apply_left Λ
      (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv Λ ((Over.map b).obj (Over.mk f)) p)
    rw [MulEquiv.symm_apply_apply] at hcomp
    have hfac : p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ) =
        ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app ((Over.map b).obj (Over.mk f))).left ≫
          Spec.map (CommRingCat.ofHom
            (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv Λ
              ((Over.map b).obj (Over.mk f)) p).ofConv) := by
      rw [hcomp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hfac]
    have hunit : ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app
        ((Over.map b).obj (Over.mk f))).left = V.toSpecΓ := by
      unfold algΓAlgSpecAdjunction
      simp only [Over.postAdjunctionRight_unit_app, ΓSpec.adjunction_unit_app,
        Adjunction.comp_unit_app, Over.comp_left, Over.homMk_left, Over.map_obj_left,
        Over.mk_left]
      change V.toSpecΓ ≫ Spec.map (𝟙 _) = V.toSpecΓ
      simp
    rw [hunit]
    have hΓ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := V)
      (B := CommRingCat.of (MonoidAlgebra R Λ))
      (CommRingCat.ofHom
        (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv Λ
          ((Over.map b).obj (Over.mk f)) p).ofConv.toRingHom)
    have hhom : (ΓSpec.adjunction.homEquiv V (op (CommRingCat.of (MonoidAlgebra R Λ))))
        (CommRingCat.ofHom
          (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv Λ
            ((Over.map b).obj (Over.mk f)) p).ofConv.toRingHom).op =
        V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv Λ
            ((Over.map b).obj (Over.mk f)) p).ofConv.toRingHom) := by
      rw [Adjunction.homEquiv_unit, ΓSpec.adjunction_unit_app]
      rfl
    rw [← AlgHom.toRingHom_eq_coe, ← hhom]
    exact ConcreteCategory.congr_hom hΓ (MonoidAlgebra.single m 1)
  have hsingle : ∀ g : Over.mk f ⟶ (splitTorusOver S idx).X,
      (Scheme.Γ.map g.left.op) (splitTorusMonomial S χ) =
        ((TauCeti.DiagonalizableGroup.schemePointsAlgΓMulEquiv Λ
          ((Over.map b).obj (Over.mk f)) (equiv.symm g) m).val : Γ(V, ⊤)) := by
    intro g
    rw [← heval (equiv.symm g), hleft g]
    unfold splitTorusMonomial
    dsimp only [R, idx, Λ, T₀, b, m]
    change (Scheme.Γ.map g.left.op)
      ((Scheme.Γ.map (pullback.fst T₀.X.hom b).op)
        ((Scheme.Γ.map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)).op) _)) = _
    simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  rw [hsingle (g₁ * g₂), hsingle g₁, hsingle g₂, map_mul, map_mul, MonoidHom.mul_apply,
    Units.val_mul]

/-- Pure monoidal lemma: for any strong monoidal functor `F` and endomorphisms `σ : 𝟙_C ⟶ 𝟙_C`,
`τ : 𝟙_D ⟶ 𝟙_D` compatible with `εIso F`, `F` sends scalar multiplication by `σ` to scalar
multiplication by `τ`. -/
private theorem monoidal_map_scalarMul {C D : Type*} [Category C] [Category D]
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
private theorem adj_monoidal_map_scalarMul {C D : Type*} [Category C] [Category D]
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
  exact monoidal_map_scalarMul F hστ A

/-- Abstract version for a general ringed-topos morphism `φ`: if `σ` and `τ` intertwine
`moduleDirectImageLaxMonoidalEpsilon φ`, then `modulePullback R S φ` sends scalar multiplication
by `σ` to scalar multiplication by `τ`. -/
private theorem modulePullback_map_scalarMul_of_directImage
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
  exact adj_monoidal_map_scalarMul (Sheaf.modulePullbackDirectImageAdjunction R S φ)
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).1
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).2
    h A

/-- If `σ : 𝒪_Z ⟶ 𝒪_Z` and `τ : 𝒪_Y ⟶ 𝒪_Y` intertwine `moduleDirectImageLaxMonoidalEpsilon`,
then `dmModulePullback u` maps scalar multiplication by `σ` to scalar multiplication by `τ`. -/
private theorem dmModulePullback_map_scalarMul_of_directImage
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
  exact modulePullback_map_scalarMul_of_directImage
    (structureSheafCommRing Z.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism u hZ hY) h A

/-- Helper: `structureSheafRingMap` applied to a sheafified presheaf section gives `sectionwiseValue`. -/
private theorem structureSheafRingMap_toSheafify_app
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
private theorem etale_moduleDirectImage_eps_app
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
private theorem etale_directImage_unit_eq_of_sectionwise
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
  rw [hσ V, etale_moduleDirectImage_eps_app g hX hX' V,
    etale_moduleDirectImage_eps_app g hX hX' V,
    structureSheafRingMap_toSheafify_app g hX hX' V.unop (bX V)]
  have h1_one : ((structureSheafRingMap g hX hX').hom.app V) 1 =
      sectionwiseValue g hX hX' V.unop 1 := by
    have hto1 : (1 : (structureSheafCommRing X.toSchPseudofunctor).obj.obj V) =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app V 1 :=
      (map_one ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app V).hom).symm
    rw [hto1]
    exact structureSheafRingMap_toSheafify_app g hX hX' V.unop 1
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

/-- `splitTorusMonomialMultiplication Z χ` coincides with `dmMonomialEndo (actFst Z.toBase) χ`. -/
private theorem splitTorusMonomialMultiplication_eq_dmMonomialEndo {S : Scheme.{u}} {r : ℕ}
    (Z : StackOver S) (χ : Fin r → ℤ) :
    splitTorusMonomialMultiplication Z χ =
      dmMonomialEndo (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase) χ := by
  obtain ⟨b, hb_val, hb_eq⟩ := splitTorusMonomialMultiplication_spec Z χ
  apply (SheafOfModules.unit _).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [hb_eq U, dmMonomialEndo_unitHomEquiv_val]
  congr 1
  apply Subtype.ext
  funext j
  exact hb_val U.unop j

/-- On any scheme point of a section pair `p : u_g(V)(W)`, the map to a scheme stack `schemeStack A`
evaluated at `V.v (p.1 j)` equals the composite `g ≫ f` evaluated at `W.v j`. -/
private theorem schemeStack_pt_eq_of_sectionPair {A : Scheme.{u}}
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

/-- Section-pair compatibility of `dmMonomialPresheafSection` along a morphism `g : X' ⟶ X`. -/
private theorem dmMonomialPresheafSection_compat {S : Scheme.{u}} {r : ℕ}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ)
    (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj W) :
    globalFunctionsMap p.1.hom ((dmMonomialPresheafSection f χ).val V) =
      (dmMonomialPresheafSection (Pseudofunctor.StrongTrans.vcomp g f) χ).val W := by
  apply Subtype.ext
  funext j
  rw [globalFunctionsMap_apply_val]
  dsimp only [NatTrans.mapElements, dmMonomialPresheafSection]
  exact (fun s => congrArg (fun m : j.1.unop ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X.left =>
    (Scheme.Γ.map m.op) s) (schemeStack_pt_eq_of_sectionPair g hX hX' f V W p j))
    (splitTorusMonomial S χ)

/-- General direct-image unit compatibility for `dmMonomialEndo`: for any morphism `g : X' ⟶ X`
of Deligne–Mumford stacks and any morphism `f : X ⟶ schemeStack T.X.left`, `dmMonomialEndo f χ`
and `dmMonomialEndo (g ≫ f) χ` intertwine `moduleDirectImageLaxMonoidalEpsilon`. -/
private theorem dmMonomialEndo_directImage_eq {S : Scheme.{u}} {r : ℕ}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) :
    dmMonomialEndo f χ ≫
      Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') =
    Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX') ≫
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
        (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp g f) χ) :=
  etale_directImage_unit_eq_of_sectionwise g hX hX'
    (dmMonomialEndo f χ)
    (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp g f) χ)
    (fun V => (dmMonomialPresheafSection f χ).val V)
    (fun W => (dmMonomialPresheafSection (Pseudofunctor.StrongTrans.vcomp g f) χ).val W)
    (dmMonomialEndo_unitHomEquiv_val f χ)
    (dmMonomialEndo_unitHomEquiv_val (Pseudofunctor.StrongTrans.vcomp g f) χ)
    (dmMonomialPresheafSection_compat g hX hX' f χ)

/-- Pulling back scalar multiplication by `splitTorusMonomialMultiplication Z χ` along any morphism
`u : R ⟶ T ×_S Z` produces scalar multiplication by `dmMonomialEndo (u ≫ actFst) χ`. -/
theorem dmModulePullback_map_splitTorusMonomial {S : Scheme.{u}} {r : ℕ}
    (Z : StackOver S)
    (hP : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    {R : StackInGroupoids.{u}} (hR : IsDeligneMumford R)
    (u : StackInGroupoids.Hom R (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (χ : Fin r → ℤ)
    (A : DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) :
    (dmModulePullback u hP hR).map
        ((λ_ A).inv ≫ (splitTorusMonomialMultiplication Z χ ▷ A) ≫ (λ_ A).hom) =
      (λ_ ((dmModulePullback u hP hR).obj A)).inv ≫
        (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp u (actFst Z.toBase)) χ ▷
          (dmModulePullback u hP hR).obj A) ≫
        (λ_ ((dmModulePullback u hP hR).obj A)).hom := by
  rw [splitTorusMonomialMultiplication_eq_dmMonomialEndo Z χ]
  exact dmModulePullback_map_scalarMul_of_directImage u hP hR
    (dmMonomialEndo_directImage_eq u hP hR (actFst Z.toBase) χ) A

/-- Composition law for `dmMonomialEndo` on the triple product `(T ×_S T) ×_S Y` of a trivial action:
multiplication by the `mulWhisker` monomial equals the composite of the `faceDrop` and `assoc ≫ actWhisker`
monomials. -/
theorem dmMonomialEndo_trivialAction_mul {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (χ : Fin r → ℤ) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let act := trivialDmStackGroupAction T Y
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.mulWhisker (actFst YOver.toBase)) χ =
      dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop (actFst YOver.toBase)) χ ≫
        dmMonomialEndo
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker) (actFst YOver.toBase)) χ := by
  intro T YOver act
  let R := tripDom (G := T.X) YOver.toBase
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  let fm := Pseudofunctor.StrongTrans.vcomp act.mulWhisker (actFst YOver.toBase)
  let fr := Pseudofunctor.StrongTrans.vcomp act.faceDrop (actFst YOver.toBase)
  let fb := Pseudofunctor.StrongTrans.vcomp
    (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker) (actFst YOver.toBase)
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  let RU := (structureSheafCommRing R.toSchPseudofunctor).obj.obj U
  have hcomp_val :
      ((SheafOfModules.unit F).unitHomEquiv
        (dmMonomialEndo fr χ ≫ dmMonomialEndo fb χ)).val U =
      show RU from
        (show RU from ((SheafOfModules.unit F).unitHomEquiv (dmMonomialEndo fr χ)).val U) *
        (show RU from ((SheafOfModules.unit F).unitHomEquiv (dmMonomialEndo fb χ)).val U) := by
    change ((dmMonomialEndo fb χ).val.app U).hom
      (((dmMonomialEndo fr χ).val.app U).hom (1 : RU)) =
      (show RU from ((dmMonomialEndo fr χ).val.app U).hom (1 : RU)) *
      (show RU from ((dmMonomialEndo fb χ).val.app U).hom (1 : RU))
    have hsmul := ((dmMonomialEndo fb χ).val.app U).hom.map_smul
      (show RU from ((dmMonomialEndo fr χ).val.app U).hom (1 : RU))
      (1 : RU)
    simpa [smul_eq_mul, mul_one] using hsmul
  rw [hcomp_val]
  rw [dmMonomialEndo_unitHomEquiv_val fm χ U,
    dmMonomialEndo_unitHomEquiv_val fr χ U,
    dmMonomialEndo_unitHomEquiv_val fb χ U]
  rw [← map_mul ((toSheafify J P).app U).hom]
  congr 1
  apply Subtype.ext
  funext j
  change ((dmMonomialPresheafSection fm χ).val U).val j =
    ((dmMonomialPresheafSection fr χ).val U).val j * ((dmMonomialPresheafSection fb χ).val U).val j
  let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
  let pt₁ : Over.mk (YOver.str x.snd) ⟶ T.X :=
    Over.homMk x.fst.fst.down.as (Discrete.eq_of_hom x.iso.hom)
  let pt₂ : Over.mk (YOver.str x.snd) ⟶ T.X :=
    Over.homMk x.fst.snd.down.as
      ((Discrete.eq_of_hom x.fst.iso.inv).trans (Discrete.eq_of_hom x.iso.hom))
  have hm_pt : ((fm.app ⟨j.1⟩).toFunctor.obj x).down.as = (pt₁ * pt₂).left := by
    have h1 := congrArg (fun k => ((k.app ⟨j.1⟩).toFunctor.obj x).down.as) act.mulWhisker_fst
    exact h1.trans (groupSquareMultiplication_point T.X ⟨j.1⟩ x.fst pt₁ pt₂ rfl rfl)
  have hr_pt : ((fr.app ⟨j.1⟩).toFunctor.obj x).down.as = pt₂.left :=
    congrArg (fun k => ((k.app ⟨j.1⟩).toFunctor.obj x).down.as) act.faceDrop_fst
  have hb_pt : ((fb.app ⟨j.1⟩).toFunctor.obj x).down.as = pt₁.left := by
    have h1 := congrArg (fun k => ((k.app ⟨j.1⟩).toFunctor.obj ((act.assoc.app ⟨j.1⟩).toFunctor.obj x)).down.as)
      act.actWhisker_fst
    have h2 := congrArg (fun k => ((k.app ⟨j.1⟩).toFunctor.obj x).down.as) act.assoc_fst
    exact h1.trans h2
  change (Scheme.Γ.map ((fm.app ⟨j.1⟩).toFunctor.obj x).down.as.op) (splitTorusMonomial S χ) =
    (Scheme.Γ.map ((fr.app ⟨j.1⟩).toFunctor.obj x).down.as.op) (splitTorusMonomial S χ) *
      (Scheme.Γ.map ((fb.app ⟨j.1⟩).toFunctor.obj x).down.as.op) (splitTorusMonomial S χ)
  rw [hm_pt, hr_pt, hb_pt, mul_comm]
  exact splitTorusMonomial_mul χ pt₁ pt₂

/-- Pulling back scalar multiplication by a monomial endomorphism along any morphism of stacks
gives scalar multiplication by the monomial endomorphism of the composite. -/
theorem dmModulePullback_map_dmMonomialEndo {S : Scheme.{u}} {r : ℕ}
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (f : StackInGroupoids.Hom X (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) (N : DifferentialStackModules X) :
    (dmModulePullback g hX hX').map
        ((λ_ N).inv ≫ (dmMonomialEndo f χ ▷ N) ≫ (λ_ N).hom) =
      (λ_ ((dmModulePullback g hX hX').obj N)).inv ≫
        (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp g f) χ ▷
          (dmModulePullback g hX hX').obj N) ≫
        (λ_ ((dmModulePullback g hX hX').obj N)).hom :=
  dmModulePullback_map_scalarMul_of_directImage g hX hX'
    (dmMonomialEndo_directImage_eq g hX hX' f χ) N

/-- If the pullback of the Laurent monomial along every scheme point of every étale chart is
the unit, then the associated monomial endomorphism is the identity. -/
theorem dmMonomialEndo_eq_one_of_pullback {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ)
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ) = 1) :
    dmMonomialEndo f χ = 𝟙 _ := by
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
  rw [h1, dmMonomialEndo_unitHomEquiv_val f χ U]
  rw [← map_one ((toSheafify J P).app U).hom]
  congr 1
  apply Subtype.ext
  funext j
  change (Scheme.Γ.map
    (((f.app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
    (splitTorusMonomial S χ) = 1
  exact h U j

/-- Composition law for monomial endomorphisms when the pullback of the monomial of the
composite is the product of the two pulled-back monomials at every scheme point. -/
theorem dmMonomialEndo_comp_of_pullback {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f₁ f₂ f₃ : StackInGroupoids.Hom R
      (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ₁ χ₂ χ₃ : Fin r → ℤ)
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      (Scheme.Γ.map
        (((f₃.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₃) =
      (Scheme.Γ.map
        (((f₁.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₁) *
      (Scheme.Γ.map
        (((f₂.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₂)) :
    dmMonomialEndo f₁ χ₁ ≫ dmMonomialEndo f₂ χ₂ = dmMonomialEndo f₃ χ₃ := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  let RU := (structureSheafCommRing R.toSchPseudofunctor).obj.obj U
  have hcomp :
      ((SheafOfModules.unit F).unitHomEquiv
        (dmMonomialEndo f₁ χ₁ ≫ dmMonomialEndo f₂ χ₂)).val U =
      show RU from
        (show RU from ((SheafOfModules.unit F).unitHomEquiv (dmMonomialEndo f₁ χ₁)).val U) *
        (show RU from ((SheafOfModules.unit F).unitHomEquiv (dmMonomialEndo f₂ χ₂)).val U) := by
    change ((dmMonomialEndo f₂ χ₂).val.app U).hom
      (((dmMonomialEndo f₁ χ₁).val.app U).hom (1 : RU)) =
      (show RU from ((dmMonomialEndo f₁ χ₁).val.app U).hom (1 : RU)) *
      (show RU from ((dmMonomialEndo f₂ χ₂).val.app U).hom (1 : RU))
    have hsmul := ((dmMonomialEndo f₂ χ₂).val.app U).hom.map_smul
      (show RU from ((dmMonomialEndo f₁ χ₁).val.app U).hom (1 : RU)) (1 : RU)
    simpa [smul_eq_mul, mul_one] using hsmul
  rw [hcomp, dmMonomialEndo_unitHomEquiv_val f₁ χ₁ U,
    dmMonomialEndo_unitHomEquiv_val f₂ χ₂ U,
    dmMonomialEndo_unitHomEquiv_val f₃ χ₃ U]
  have hs : ((dmMonomialPresheafSection f₁ χ₁).val U) *
      ((dmMonomialPresheafSection f₂ χ₂).val U) =
      (dmMonomialPresheafSection f₃ χ₃).val U := by
    apply Subtype.ext
    funext j
    change (Scheme.Γ.map
        (((f₁.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₁) *
      (Scheme.Γ.map
        (((f₂.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₂) =
      (Scheme.Γ.map
        (((f₃.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ₃)
    exact (h U j).symm
  rw [← map_mul ((toSheafify J P).app U).hom, hs]

end HodgeAtoms
