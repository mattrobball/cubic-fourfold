module
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.opens
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.RepresentedBy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.projective_over_base
import Hironaka.Scheme.ProjectiveBundle.BlowUp

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Restricting a Grothendieck-projective morphism to an open subscheme of its target
remains Grothendieck-projective. -/
theorem isGrothendieckProjective_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S)
    [IsGrothendieckProjective f] (V : S.Opens) : IsGrothendieckProjective (f ∣_ V) := by
  have : IsGrothendieckProjective (pullback.snd f V.ι) :=
    isGrothendieckProjective_pullback_snd f V.ι
  have hpb := (isPullback_morphismRestrict f V).flip
  rw [← hpb.isoPullback_hom_snd]
  exact IsGrothendieckProjective.isIso_comp hpb.isoPullback.hom (pullback.snd f V.ι)

/-- The inverse of `pullbackOpensIso` is natural in morphisms of test schemes over `V`. -/
theorem pullbackOpensIso_inv_naturality {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (V : S.Opens) {T' T : Over V.toScheme} (a : T' ⟶ T) :
    (pullbackOpensIso W w V T').inv ≫ ((Over.pullback (w ∣_ V)).map a).left =
      ((Over.pullback w).map ((Over.map V.ι).map a)).left ≫ (pullbackOpensIso W w V T).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  apply pullback.hom_ext
  · calc (((Over.pullback (w ∣_ V)).map a).left ≫ (pullbackOpensIso W w V T).hom) ≫
            pullback.fst ((Over.map V.ι).obj T).hom w
        = ((Over.pullback (w ∣_ V)).map a).left ≫ (pullbackOpensIso W w V T).hom ≫
            pullback.fst (T.hom ≫ V.ι) w := Category.assoc _ _ _
      _ = ((Over.pullback (w ∣_ V)).map a).left ≫ pullback.fst T.hom (w ∣_ V) := by
            rw [pullbackOpensIso_hom_fst]
      _ = pullback.fst T'.hom (w ∣_ V) ≫ a.left := by
            simp only [Over.pullback_map_left, pullback.lift_fst]
      _ = ((pullbackOpensIso W w V T').hom ≫ pullback.fst (T'.hom ≫ V.ι) w) ≫ a.left := by
            rw [pullbackOpensIso_hom_fst]
      _ = (pullbackOpensIso W w V T').hom ≫ pullback.fst ((Over.map V.ι).obj T').hom w ≫
            ((Over.map V.ι).map a).left := Category.assoc _ _ _
      _ = (pullbackOpensIso W w V T').hom ≫
            ((Over.pullback w).map ((Over.map V.ι).map a)).left ≫
              pullback.fst ((Over.map V.ι).obj T).hom w := by
            simp only [Over.pullback_map_left, pullback.lift_fst]
      _ = ((pullbackOpensIso W w V T').hom ≫
            ((Over.pullback w).map ((Over.map V.ι).map a)).left) ≫
              pullback.fst ((Over.map V.ι).obj T).hom w := (Category.assoc _ _ _).symm
  · calc (((Over.pullback (w ∣_ V)).map a).left ≫ (pullbackOpensIso W w V T).hom) ≫
            pullback.snd ((Over.map V.ι).obj T).hom w
        = ((Over.pullback (w ∣_ V)).map a).left ≫ (pullbackOpensIso W w V T).hom ≫
            pullback.snd (T.hom ≫ V.ι) w := Category.assoc _ _ _
      _ = ((Over.pullback (w ∣_ V)).map a).left ≫
            pullback.snd T.hom (w ∣_ V) ≫ (w ⁻¹ᵁ V).ι := by
            rw [pullbackOpensIso_hom_snd]
      _ = (((Over.pullback (w ∣_ V)).map a).left ≫ pullback.snd T.hom (w ∣_ V)) ≫
            (w ⁻¹ᵁ V).ι := (Category.assoc _ _ _).symm
      _ = pullback.snd T'.hom (w ∣_ V) ≫ (w ⁻¹ᵁ V).ι := by
            simp only [Over.pullback_map_left, pullback.lift_snd]
      _ = (pullbackOpensIso W w V T').hom ≫ pullback.snd (T'.hom ≫ V.ι) w :=
            (pullbackOpensIso_hom_snd W w V T').symm
      _ = (pullbackOpensIso W w V T').hom ≫
            ((Over.pullback w).map ((Over.map V.ι).map a)).left ≫
              pullback.snd ((Over.map V.ι).obj T).hom w := by
            simp only [Over.pullback_map_left, pullback.lift_snd]
            rfl
      _ = ((pullbackOpensIso W w V T').hom ≫
            ((Over.pullback w).map ((Over.map V.ι).map a)).left) ≫
              pullback.snd ((Over.map V.ι).obj T).hom w := (Category.assoc _ _ _).symm

/-- A representative of the bihomogeneous Hilbert functor of the restricted morphism `w|_V`
represents the restriction of the global bihomogeneous Hilbert functor to `Over V`. -/
theorem nonempty_representableBy_restrict {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (V : S.Opens) [IsGrothendieckProjective (w ∣_ V)] (H : Over V.toScheme)
    (r : (bihomogeneousHilbertSubfunctor (w ⁻¹ᵁ V).toScheme (w ∣_ V)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂)
      poly).toFunctor.RepresentableBy H) :
    Nonempty (((Over.map V.ι).op ⋙
      (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).RepresentableBy H) := by
  have hmap : ∀ (T : Over V.toScheme) (I : (pullback T.hom (w ∣_ V)).IdealSheafData),
      I.map (pullbackOpensIso W w V T).hom = I.comap (pullbackOpensIso W w V T).inv := by
    intro T I
    have h1 := comap_map_of_isClosedImmersion I (pullbackOpensIso W w V T).hom
    have h2 := congrArg (Scheme.IdealSheafData.comap · (pullbackOpensIso W w V T).inv) h1
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h2
    exact h2
  let e : (bihomogeneousHilbertSubfunctor (w ⁻¹ᵁ V).toScheme (w ∣_ V)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂)
        poly).toFunctor ≅
      (Over.map V.ι).op ⋙ (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor :=
    NatIso.ofComponents
      (fun T => Equiv.toIso
        { toFun := fun I =>
            ⟨I.1.comap (pullbackOpensIso W w V T.unop).inv, by
              rw [← hmap T.unop I.1]
              exact (hilbertFiberCondition_opens W w L₁ L₂ poly V T.unop I.1).mp I.2⟩
          invFun := fun J =>
            ⟨J.1.comap (pullbackOpensIso W w V T.unop).hom, by
              refine (hilbertFiberCondition_opens W w L₁ L₂ poly V T.unop _).mpr ?_
              rw [hmap T.unop _, ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
                Scheme.IdealSheafData.comap_id]
              exact J.2⟩
          left_inv := fun I => Subtype.ext (by
            dsimp only
            rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
              Scheme.IdealSheafData.comap_id])
          right_inv := fun J => Subtype.ext (by
            dsimp only
            rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
              Scheme.IdealSheafData.comap_id]) })
      (fun {T₁ T₂} f => by
        refine ConcreteCategory.hom_ext _ _ fun I => Subtype.ext ?_
        change (I.1.comap ((Over.pullback (w ∣_ V)).map f.unop).left).comap
            (pullbackOpensIso W w V T₂.unop).inv =
          (I.1.comap (pullbackOpensIso W w V T₁.unop).inv).comap
            ((Over.pullback w).map ((Over.map V.ι).map f.unop)).left
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullbackOpensIso_inv_naturality W w V f.unop])
  exact ⟨r.ofIso e⟩

end HodgeAtoms.BihomogeneousHilbert
