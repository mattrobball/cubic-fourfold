module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- For `f : y ⟶ y'` in the opposite of the contravariant Grothendieck construction,
the top-open section `s` at `y.unop`, after pullback of sections along `f.unop.base`,
identification via `pullback_obj_obj`, the test-point transition for `f.unop`, and
inverse `pullbackId` and `M.pullbackIso` at the identity slice over `y'.unop`,
equals the carrier map along `f` of the `y.unop` identity-slice transport of `s`. -/
@[blueprint "stackFiniteLocallyFree_carrierProjection_naturality"]
theorem stackFiniteLocallyFree_carrierProjection_naturality
    (M : StackFiniteLocallyFreeModule Z)
    {y y' : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : y ⟶ y')
    (s : (M.pullback y.unop).obj.val.obj (op ⊤)) :
    ((M.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop))))
      (((Scheme.Modules.pullbackId y'.unop.base).inv.app
        (M.pullback y'.unop).obj).val.app (op ⊤)
        (((stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤))
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
            (M.pullback y.unop)).symm).val.app (op ⊤))
            (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s)))) =
      (M.carrier.val.map f)
        ((M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
          (((Scheme.Modules.pullbackId y.unop.base).inv.app
            (M.pullback y.unop).obj).val.app (op ⊤) s)) := by
  -- Step 1: the identity-slice transport of the top-open transition equals the inverse
  -- slice comparison at the source slice (helper below).
  have h1 : ∀ t : ((Scheme.Modules.pullback f.unop.base).obj
      (M.pullback y.unop).obj).val.obj (op ⊤),
      (M.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop)))
        (((Scheme.Modules.pullbackId y'.unop.base).inv.app
          (M.pullback y'.unop).obj).val.app (op ⊤)
          ((stackFiniteLocallyFree_transApp M f.unop ⊤).hom t)) =
        (M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t := by
    -- both sides are sections of the carrier at `y'.unop`; precompose with the inverse
    -- components and use bijectivity of the top-open pullback of sections.
    have hinv : ∀ t : ((Scheme.Modules.pullback f.unop.base).obj
        (M.pullback y.unop).obj).val.obj (op ⊤),
        ((Scheme.Modules.pullbackId y'.unop.base).inv.app
          (M.pullback y'.unop).obj).val.app (op ⊤)
          ((stackFiniteLocallyFree_transApp M f.unop ⊤).hom t) =
        (M.pullbackIso y'.unop).hom.app (op (Over.mk (𝟙 y'.unop)))
          ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t) := by
      intro t
      -- the top-open test point and its slice inclusion, as in `stackFiniteLocallyFree_transApp`
      let V : y'.unop.base.Opens := ⊤
      let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
        ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj
          y'.unop.fiber⟩
      let j_V : y'_V ⟶ y'.unop := ⟨V.ι, 𝟙 _⟩
      let α := Scheme.Modules.bigSectionsRestrictLE (M.pullback y.unop).obj V.ι rfl V ⊤ (by simp) t
      let β := V.ι.pullbackSectionsLE (M.pullback y'.unop).obj V ⊤ (by simp)
      have hβ : Function.Bijective β :=
        Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y'.unop).obj V ⊤ rfl
      -- round trips of the identity-pullback comparison
      have hpid : ∀ w : (M.pullback y'.unop).obj.val.obj (op ⊤),
          ((Scheme.Modules.pullbackId y'.unop.base).hom.app
            (M.pullback y'.unop).obj).val.app (op ⊤)
            (((Scheme.Modules.pullbackId y'.unop.base).inv.app
              (M.pullback y'.unop).obj).val.app (op ⊤) w) = w := by
        intro w
        exact congrArg (fun η => (η.app (M.pullback y'.unop).obj).val.app (op ⊤) w)
          (Scheme.Modules.pullbackId y'.unop.base).inv_hom_id
      have hpid2 : ∀ w : ((Scheme.Modules.pullback (𝟙 y'.unop.base)).obj
          (M.pullback y'.unop).obj).val.obj (op ⊤),
          ((Scheme.Modules.pullbackId y'.unop.base).inv.app
            (M.pullback y'.unop).obj).val.app (op ⊤)
            (((Scheme.Modules.pullbackId y'.unop.base).hom.app
              (M.pullback y'.unop).obj).val.app (op ⊤) w) = w := by
        intro w
        exact congrArg (fun η => (η.app (M.pullback y'.unop).obj).val.app (op ⊤) w)
          (Scheme.Modules.pullbackId y'.unop.base).hom_inv_id
      -- the top-open component of the transition, opened up through the bijectivity of β
      have hL : β ((stackFiniteLocallyFree_transApp M f.unop ⊤).hom t) =
          (M.pullbackIso y'.unop).hom.app (op (Over.mk j_V))
            ((M.pullbackIso y.unop).inv.app (op (Over.mk (j_V ≫ f.unop))) α) := by
        change β ((Equiv.ofBijective β hβ).symm _) = _
        exact (Equiv.ofBijective β hβ).apply_symm_apply _
      -- the map of the big-site presheaf along the slice morphism is the restriction of sections
      have hQe : (((PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y.unop)) _).obj
          (M.pullback y.unop).obj.bigPresheaf :
        PresheafOfModules.{u}
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y.unop)).op ⋙ (Scheme.bigRingCatSheaf (y.unop.base)).obj))).map
        (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop)) t = α := by
        have h1 := congrArg (fun φ => φ.hom t)
          (PresheafOfModules.pushforward₀Obj_map (Over.post
            (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y.unop))
          (Scheme.bigRingCatSheaf (y.unop.base)).obj
          (M.pullback y.unop).obj.bigPresheaf
          (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop)))
        have hop : (M.pullback y.unop).obj.bigPresheaf.map
            ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
                (X := y.unop)).op.map
              (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop))) =
          (M.pullback y.unop).obj.bigPresheaf.map
            (((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
                (X := y.unop)).map
              (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop)).op) := rfl
        have h2 := congrArg (fun φ => φ.hom t) hop
        have h3 := Scheme.Modules.bigPresheaf_map_apply (M.pullback y.unop).obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y.unop)).map
            (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop)) t
        have h4 := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
          (M.pullback y.unop).obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y.unop)).map
            (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop)) t
        exact h1.trans (h2.trans (h3.trans h4))
      -- naturality moves the inverse comparison from the slice `j_V ≫ f.unop` to `f.unop`
      have hstep2 : (M.pullbackIso y.unop).inv.app (op (Over.mk (j_V ≫ f.unop))) α =
          M.carrier.val.map (op j_V)
            ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t) := by
        have hnat := (M.pullbackIso y.unop).inv.naturality
          (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f.unop) ⟶ Over.mk f.unop))
        have h1 := congrArg (fun φ => φ.hom t) hnat
        refine Eq.trans ?_ (Eq.trans h1 ?_)
        · rw [← hQe]
          rfl
        · rfl
      have hQe' : (((PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y'.unop)) _).obj
          (M.pullback y'.unop).obj.bigPresheaf :
        PresheafOfModules.{u}
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y'.unop)).op ⋙ (Scheme.bigRingCatSheaf (y'.unop.base)).obj))).map
        (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop)))
        ((M.pullbackIso y'.unop).hom.app (op (Over.mk (𝟙 y'.unop)))
          ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)) =
        Scheme.Modules.bigSectionsRestrict (M.pullback y'.unop).obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y'.unop)).map (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop)))
          ((M.pullbackIso y'.unop).hom.app (op (Over.mk (𝟙 y'.unop)))
            ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)) := by
        have h1 := congrArg (fun φ => φ.hom ((M.pullbackIso y'.unop).hom.app
            (op (Over.mk (𝟙 y'.unop)))
            ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)))
          (PresheafOfModules.pushforward₀Obj_map (Over.post
            (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y'.unop))
          (Scheme.bigRingCatSheaf (y'.unop.base)).obj
          (M.pullback y'.unop).obj.bigPresheaf
          (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop))))
        have hop' : (M.pullback y'.unop).obj.bigPresheaf.map
            ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
                (X := y'.unop)).op.map
              (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop)))) =
          (M.pullback y'.unop).obj.bigPresheaf.map
            (((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
                (X := y'.unop)).map
              (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop))).op) := rfl
        have h2 := congrArg (fun φ => φ.hom ((M.pullbackIso y'.unop).hom.app
            (op (Over.mk (𝟙 y'.unop)))
            ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t))) hop'
        exact h1.trans h2
      -- naturality moves the comparison at the slice `j_V` to the identity slice of `y'.unop`
      let B : ((Scheme.Modules.pullback (𝟙 y'.unop.base)).obj
          (M.pullback y'.unop).obj).val.obj (op ⊤) :=
        (M.pullbackIso y'.unop).hom.app (op (Over.mk (𝟙 y'.unop)))
          ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)
      have hstep3 : (M.pullbackIso y'.unop).hom.app (op (Over.mk j_V))
          (M.carrier.val.map (op j_V)
            ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)) =
          Scheme.Modules.bigSectionsRestrict (M.pullback y'.unop).obj
            ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y'.unop)).map (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop)))
            B := by
        have hnat := (M.pullbackIso y'.unop).hom.naturality
          (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop)))
        have h1 := congrArg (fun φ => φ.hom
          ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t)) hnat
        refine Eq.trans ?_ (Eq.trans h1 ?_)
        · rfl
        · rw [← hQe']
          rfl
      have key : β (((Scheme.Modules.pullbackId y'.unop.base).hom.app
            (M.pullback y'.unop).obj).val.app (op ⊤)
          (((Scheme.Modules.pullbackId y'.unop.base).inv.app
            (M.pullback y'.unop).obj).val.app (op ⊤)
            ((stackFiniteLocallyFree_transApp M f.unop ⊤).hom t))) =
          β (((Scheme.Modules.pullbackId y'.unop.base).hom.app
            (M.pullback y'.unop).obj).val.app (op ⊤) B) := by
        rw [hpid, hL, hstep2, hstep3]
        -- goal: bigSectionsRestrict along the slice morphism equals β after the identity comparison
        have h4' := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
          (M.pullback y'.unop).obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y'.unop)).map
            (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'.unop))) B
        rw [h4']
        change Scheme.Modules.bigSectionsRestrictLE (M.pullback y'.unop).obj
          (⊤ : y'.unop.base.Opens).ι
          (show (⊤ : y'.unop.base.Opens).ι ≫ 𝟙 y'.unop.base =
            (⊤ : y'.unop.base.Opens).ι from by simp) ⊤ ⊤ (by simp) B = β
          (((Scheme.Modules.pullbackId y'.unop.base).hom.app
            (M.pullback y'.unop).obj).val.app (op ⊤) B)
        have h5' := Scheme.Modules.bigSectionsRestrictLE_apply (M.pullback y'.unop).obj
          (⊤ : y'.unop.base.Opens).ι
          (show (⊤ : y'.unop.base.Opens).ι ≫ 𝟙 y'.unop.base =
            (⊤ : y'.unop.base.Opens).ι from by simp) ⊤ ⊤ (by simp) B
        rw [h5', Scheme.Modules.pullbackComp_id_hom
          (⊤ : y'.unop.base.Opens).ι (M.pullback y'.unop).obj]
        -- both sides are the same pullback of the identity comparison along `V.ι`
        have h6' := Scheme.Hom.pullbackSectionsLE_naturality
          (g := (⊤ : y'.unop.base.Opens).ι)
          (M := (Scheme.Modules.pullback (𝟙 y'.unop.base)).obj (M.pullback y'.unop).obj)
          (U := ⊤)
          (V := ⊤)
          (hV := by simp)
          (N := (M.pullback y'.unop).obj)
          (φ := (Scheme.Modules.pullbackId y'.unop.base).hom.app (M.pullback y'.unop).obj)
          (s := B)
        exact h6'
      -- cancel the bijections to obtain the statement
      refine Eq.trans (hpid2 _).symm (Eq.trans ?_ (hpid2 B))
      rw [hβ.1 key]
    intro t
    rw [hinv t]
    exact congrArg (fun η => (η.app (op (Over.mk (𝟙 y'.unop))))
      ((M.pullbackIso y.unop).inv.app (op (Over.mk f.unop)) t))
      (M.pullbackIso y'.unop).hom_inv_id
  -- round trips of the identity-pullback comparison at the point `y.unop`
  have hpidY : ∀ w : (M.pullback y.unop).obj.val.obj (op ⊤),
      ((Scheme.Modules.pullbackId y.unop.base).hom.app
        (M.pullback y.unop).obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (M.pullback y.unop).obj).val.app (op ⊤) w) = w := by
    intro w
    exact congrArg (fun η => (η.app (M.pullback y.unop).obj).val.app (op ⊤) w)
      (Scheme.Modules.pullbackId y.unop.base).inv_hom_id
  have hpid2Y : ∀ w : ((Scheme.Modules.pullback (𝟙 y.unop.base)).obj
      (M.pullback y.unop).obj).val.obj (op ⊤),
      ((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId y.unop.base).hom.app
          (M.pullback y.unop).obj).val.app (op ⊤) w) = w := by
    intro w
    exact congrArg (fun η => (η.app (M.pullback y.unop).obj).val.app (op ⊤) w)
      (Scheme.Modules.pullbackId y.unop.base).hom_inv_id
  -- the identity-pullback inverse is the pullback of sections along the identity
  have hpid_eq : ((Scheme.Modules.pullbackId y.unop.base).inv.app
      (M.pullback y.unop).obj).val.app (op ⊤) s =
    Scheme.Hom.pullbackSections (𝟙 y.unop.base) (M.pullback y.unop).obj ⊤ s := by
    have h1 := Scheme.Hom.pullbackSections_id (M.pullback y.unop).obj ⊤ s
    have h2 := congrArg (fun w => ((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) w) h1
    have h3 := hpid2Y (Scheme.Hom.pullbackSections (𝟙 y.unop.base)
      (M.pullback y.unop).obj ⊤ s)
    exact h2.symm.trans h3
  -- the big-site restriction of the pulled-back section is the pullback of the section
  have hQB : (((PresheafOfModules.pushforward₀ (Over.post
        (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y.unop)) _).obj
      (M.pullback y.unop).obj.bigPresheaf :
    PresheafOfModules.{u}
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
          (X := y.unop)).op ⋙ (Scheme.bigRingCatSheaf (y.unop.base)).obj))).map
      (op (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop)))
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s) =
    f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s := by
    have h1 := congrArg (fun φ => φ.hom
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (M.pullback y.unop).obj).val.app (op ⊤) s))
      (PresheafOfModules.pushforward₀Obj_map (Over.post
        (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y.unop))
      (Scheme.bigRingCatSheaf (y.unop.base)).obj
      (M.pullback y.unop).obj.bigPresheaf
      (op (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop))))
    have hop : (M.pullback y.unop).obj.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y.unop)).op.map
          (op (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop)))) =
      (M.pullback y.unop).obj.bigPresheaf.map
        (((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y.unop)).map
          (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop))).op) := rfl
    have h2 := congrArg (fun φ => φ.hom
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (M.pullback y.unop).obj).val.app (op ⊤) s)) hop
    have h3 := Scheme.Modules.bigPresheaf_map_apply (M.pullback y.unop).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
          (X := y.unop)).map
        (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop)))
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s)
    have h4 := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
      (M.pullback y.unop).obj
      ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
          (X := y.unop)).map
        (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop)))
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s)
    refine h1.trans (h2.trans (h3.trans h4)) |>.trans ?_
    -- the restriction along the base morphism of the pulled-back section is its pullback
    change Scheme.Modules.bigSectionsRestrictLE (M.pullback y.unop).obj
      f.unop.base (show f.unop.base ≫ 𝟙 y.unop.base = f.unop.base from by simp) ⊤ ⊤
      (by simp)
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s) =
      f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s
    have h5 := Scheme.Modules.bigSectionsRestrictLE_apply (M.pullback y.unop).obj
      f.unop.base (show f.unop.base ≫ 𝟙 y.unop.base = f.unop.base from by simp) ⊤ ⊤
      (by simp)
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s)
    rw [h5, Scheme.Modules.pullbackComp_id_hom f.unop.base (M.pullback y.unop).obj]
    have h6 := Scheme.Hom.pullbackSectionsLE_naturality
      (g := f.unop.base)
      (M := (Scheme.Modules.pullback (𝟙 y.unop.base)).obj (M.pullback y.unop).obj)
      (U := ⊤) (V := ⊤) (hV := by simp)
      (N := (M.pullback y.unop).obj)
      (φ := (Scheme.Modules.pullbackId y.unop.base).hom.app (M.pullback y.unop).obj)
      (s := ((Scheme.Modules.pullbackId y.unop.base).inv.app
        (M.pullback y.unop).obj).val.app (op ⊤) s)
    exact h6.trans (by
      rw [hpid_eq]
      exact (congrArg (fun w => Scheme.Hom.pullbackSectionsLE f.unop.base
          (M.pullback y.unop).obj ⊤ ⊤ (by simp) w)
        (Scheme.Hom.pullbackSections_id (M.pullback y.unop).obj ⊤ s)).trans
        (Scheme.Hom.pullbackSectionsLE_self f.unop.base (M.pullback y.unop).obj ⊤ s))
  -- the carrier restriction along `f` is naturality of the slice comparison
  have hR : (M.carrier.val.map f)
      ((M.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (M.pullback y.unop).obj).val.app (op ⊤) s)) =
    (M.pullbackIso y.unop).inv.app (op (Over.mk f.unop))
      (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s) := by
    have hnat := (M.pullbackIso y.unop).inv.naturality
      (op (Over.homMk f.unop (by simp) : Over.mk f.unop ⟶ Over.mk (𝟙 y.unop)))
    have h1 := congrArg (fun φ => φ.hom
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (M.pullback y.unop).obj).val.app (op ⊤) s)) hnat
    rw [← hQB]
    exact h1.symm
  -- the top-open component of the transition on the pulled-back section
  have hstepA : (stackFiniteLocallyFree_trans M f.unop).hom.hom.val.app (op ⊤)
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (M.pullback y.unop)).symm).val.app (op ⊤)
        (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s))) =
    (stackFiniteLocallyFree_transApp M f.unop ⊤).hom
      (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s) := by
    have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
        (M.pullback y.unop)).symm ≫
        (stackFiniteLocallyFree_trans M f.unop).hom.hom =
        ⟨(PresheafOfModules.isoMk (fun V => stackFiniteLocallyFree_transApp M f.unop V.unop)
          (fun {_ _} g => stackFiniteLocallyFree_trans_naturality M f.unop g)).hom⟩ := by
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
        (M.pullback y.unop)).symm ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.unop.base
          (M.pullback y.unop)) ≫ _ = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun φ => φ.val.app (op ⊤)
      (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s)) hmor
  rw [hstepA, h1 (f.unop.base.pullbackSections (M.pullback y.unop).obj ⊤ s), hR]

end HodgeAtoms.Stack
