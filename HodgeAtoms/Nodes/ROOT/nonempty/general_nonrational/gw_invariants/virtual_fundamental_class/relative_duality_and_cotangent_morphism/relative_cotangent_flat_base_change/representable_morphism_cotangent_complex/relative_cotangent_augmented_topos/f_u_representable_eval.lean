module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Functor Opposite

namespace HodgeAtoms.Stack

universe w

/-- Naturality and adjoint-transpose evaluation of the canonical identification
`f_u⁻¹(a_J(h_c)) ≅ u(c)` for the geometric morphism `f_u` induced by a covering-flat functor. -/
@[blueprint "f_u_representable_eval"]
theorem f_u_representable_eval
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))] :
    let geom := f_u J K u h_sieve
    let η := fun c : C => inverse_image_sheafified_representable J K u h_sieve c
    (∀ {c c' : C} (k : c ⟶ c'),
      (η c).inv ≫
        geom.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k)) ≫
        (η c').hom = u.map k) ∧
    (∀ (G : Sheaf K (Type w)) (c : C) (φ : u.obj c ⟶ G),
      let s' : (presheafToSheaf J (Type w)).obj (yoneda.obj c) ⟶ geom.R.obj G :=
        ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm (show (geom.R.obj G).obj.obj (op c) from φ))
      (η c).inv ≫ (geom.adj.homEquiv _ _).symm s' = φ) := by
  intro geom η
  let L0 := uliftYoneda.{w}.leftKanExtension u
  let R' := Presheaf.restrictedULiftYoneda.{w} u
  let adj0 : L0 ⊣ R' :=
    Presheaf.restrictedULiftYonedaAdjunction (L := L0) (uliftYoneda.{w}.leftKanExtensionUnit u)
  let isoR : R' ≅ geom.R ⋙ sheafToPresheaf J (Type w) :=
    isoWhiskerRight (uliftYonedaIsoYoneda.{w, w} (C := Sheaf K (Type w)))
      ((whiskeringLeft Cᵒᵖ (Sheaf K (Type w))ᵒᵖ (Type w)).obj u.op)
  let η₂ (c : C) := L0.mapIso ((uliftYonedaIsoYoneda.{w, w} (C := C)).app c)
  let η₃ (c : C) := (Presheaf.isExtensionAlongULiftYoneda.{w} u).app c
  have hη_inv (c : C) :
      (η c).inv = (η₃ c).inv ≫ (η₂ c).hom ≫
        L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)) :=
    inverse_image_sheafified_representable_inv J K u h_sieve c
  have : ∀ c : C, IsIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c))) := by
    intro c
    have : IsIso ((η₃ c).inv ≫ (η₂ c).hom ≫
        L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c))) :=
      hη_inv c ▸ inferInstanceAs (IsIso (η c).inv)
    have : IsIso ((η₂ c).hom ≫
        L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c))) :=
      IsIso.of_isIso_comp_left (η₃ c).inv _
    exact IsIso.of_isIso_comp_left (η₂ c).hom _
  let η₁ (c : C) := asIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)))
  have hη (c : C) : η c = (η₁ c).symm ≪≫ (η₂ c).symm ≪≫ η₃ c := by
    apply Iso.ext_inv
    simpa only [η₁, Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc] using hη_inv c
  constructor
  · intro c c' k
    rw [Iso.inv_comp_eq, hη c, hη c']
    change L0.map ((sheafToPresheaf J (Type w)).map
        ((presheafToSheaf J (Type w)).map (yoneda.map k))) ≫
        (η₁ c').inv ≫ (η₂ c').inv ≫ (η₃ c').hom =
      ((η₁ c).inv ≫ (η₂ c).inv ≫ (η₃ c).hom) ≫ u.map k
    have h1 : L0.map (yoneda.map k) ≫ (η₁ c').hom =
        (η₁ c).hom ≫ L0.map ((sheafToPresheaf J (Type w)).map
          ((presheafToSheaf J (Type w)).map (yoneda.map k))) := by
      dsimp only [η₁, asIso_hom]
      rw [← L0.map_comp, ← L0.map_comp]
      congr 1
      exact (sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map k)
    have h1' : L0.map ((sheafToPresheaf J (Type w)).map
          ((presheafToSheaf J (Type w)).map (yoneda.map k))) ≫ (η₁ c').inv =
        (η₁ c).inv ≫ L0.map (yoneda.map k) := by
      rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
    have h2 : L0.map (uliftYoneda.{w}.map k) ≫ (η₂ c').hom =
        (η₂ c).hom ≫ L0.map (yoneda.map k) := by
      dsimp only [η₂, Functor.mapIso_hom]
      rw [← L0.map_comp, ← L0.map_comp]
      exact congrArg L0.map ((uliftYonedaIsoYoneda.{w, w} (C := C)).hom.naturality k)
    have h2' : L0.map (yoneda.map k) ≫ (η₂ c').inv =
        (η₂ c).inv ≫ L0.map (uliftYoneda.{w}.map k) := by
      rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
    have h3 : L0.map (uliftYoneda.{w}.map k) ≫ (η₃ c').hom =
        (η₃ c).hom ≫ u.map k :=
      (Presheaf.isExtensionAlongULiftYoneda.{w} u).hom.naturality k
    rw [← Category.assoc, h1', Category.assoc, ← Category.assoc (L0.map (yoneda.map k)), h2',
      Category.assoc, Category.assoc, h3]
    simp only [Category.assoc]
  · intro G c φ s'
    refine (Iso.inv_comp_eq (η c)).2 ?_
    apply (geom.adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply ((sheafificationAdjunction J (Type w)).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    symm
    -- Expand geom.adj.homEquiv and sheafificationAdjunction.homEquiv
    have h_sh : (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj c) (geom.R.obj G)
        (geom.adj.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj c)) G ((η c).hom ≫ φ)) =
        (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c) ≫
          (sheafToPresheaf J (Type w)).map
            (geom.adj.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj c)) G ((η c).hom ≫ φ)) := rfl
    erw [h_sh]
    -- Unfold restrictFullyFaithful on homEquiv
    have h_rf : (sheafToPresheaf J (Type w)).map
        (geom.adj.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj c)) G ((η c).hom ≫ φ)) =
        adj0.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj c)).obj G ((η c).hom ≫ φ) ≫
          isoR.hom.app G := by
      change (sheafToPresheaf J (Type w)).map
        ((fullyFaithfulSheafToPresheaf J (Type w)).preimage
          (adj0.homEquiv _ _ ((Functor.rightUnitor _).hom.app _ ≫ (η c).hom ≫ φ) ≫
            ((Functor.leftUnitor R').hom.app G ≫ isoR.hom.app G))) = _
      rw [Functor.FullyFaithful.map_preimage]
      simp only [Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app, Category.id_comp]
      rfl
    erw [h_rf, ← Category.assoc, ← adj0.homEquiv_naturality_left]
    have hcancel1 : L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)) ≫
        (η c).hom = (η₂ c).inv ≫ (η₃ c).hom := by
      rw [hη c]
      change (η₁ c).hom ≫ (η₁ c).inv ≫ (η₂ c).inv ≫ (η₃ c).hom = (η₂ c).inv ≫ (η₃ c).hom
      rw [Iso.hom_inv_id_assoc]
    rw [← Category.assoc (L0.map _), hcancel1, Category.assoc]
    -- Evaluate yonedaEquiv at 𝟙 c
    dsimp only [Functor.id_obj]
    have hyon : yonedaEquiv ((adj0.homEquiv (yoneda.obj c) G ((η₂ c).inv ≫ (η₃ c).hom ≫ φ)) ≫
        isoR.hom.app G) =
        (isoR.hom.app G).app (op c)
          ((adj0.homEquiv (yoneda.obj c) G ((η₂ c).inv ≫ (η₃ c).hom ≫ φ)).app (op c) (𝟙 c)) := rfl
    erw [hyon]
    have h_ulift : (𝟙 c : (yoneda.obj c).obj (op c)) =
        ((uliftYonedaIsoYoneda.{w, w} (C := C)).hom.app c).app (op c) (ULift.up (𝟙 c)) := rfl
    rw [h_ulift]
    have hnat2 : ((adj0.homEquiv (yoneda.obj c) G ((η₂ c).inv ≫ (η₃ c).hom ≫ φ)).app (op c))
          (((uliftYonedaIsoYoneda.{w, w} (C := C)).hom.app c).app (op c) (ULift.up (𝟙 c))) =
        ((adj0.homEquiv (uliftYoneda.{w}.obj c) G
          ((η₂ c).hom ≫ (η₂ c).inv ≫ (η₃ c).hom ≫ φ)).app (op c)) (ULift.up (𝟙 c)) := by
      have h := NatTrans.congr_app
        (adj0.homEquiv_naturality_left ((uliftYonedaIsoYoneda.{w, w} (C := C)).hom.app c)
          ((η₂ c).inv ≫ (η₃ c).hom ≫ φ)) (op c)
      exact (ConcreteCategory.congr_hom (CC := fun X ↦ X) h (ULift.up (𝟙 c))).symm
    rw [hnat2, Iso.hom_inv_id_assoc]
    -- Now adj0.homEquiv on (η₃ c).hom ≫ φ evaluated at ULift.up (𝟙 c)
    rw [adj0.homEquiv_naturality_right]
    have hunit : (adj0.homEquiv (uliftYoneda.{w}.obj c) (u.obj c) (η₃ c).hom).app (op c)
        (ULift.up (𝟙 c)) = ULift.up (𝟙 (u.obj c)) := by
      dsimp only [adj0, η₃, L0, R']
      rw [Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app]
      have hid : uliftYonedaEquiv.symm (ULift.up (𝟙 c)) = 𝟙 (uliftYoneda.{w}.obj c) := by
        apply uliftYonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
      change ULift.up (((Presheaf.isExtensionAlongULiftYoneda.{w} u).inv.app c) ≫
        ((Presheaf.isExtensionAlongULiftYoneda.{w} u).hom.app c)) = ULift.up (𝟙 (u.obj c))
      rw [Iso.inv_hom_id_app]
    change ((isoR.hom.app G).app (op c))
      (((R'.map φ).app (op c))
        ((adj0.homEquiv (uliftYoneda.{w}.obj c) (u.obj c) (η₃ c).hom).app (op c) (ULift.up (𝟙 c)))) = φ
    rw [hunit]
    simp [isoR, R', Presheaf.restrictedULiftYoneda]
    rfl

end HodgeAtoms.Stack
