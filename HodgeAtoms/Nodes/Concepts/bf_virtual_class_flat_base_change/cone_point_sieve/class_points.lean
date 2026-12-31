module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api

/-!
# The equation of the cone through classes of points

Let `π : Y ⟶ X` be a map of stacks, `z` a point of `Y`, and suppose that the points of the normal cones of
charts have classes in an abelian presheaf which can be compared with the class of `z` by the equation of the
cone. Then the classes of points of the normal cones which are the class of `z` give, locally, solutions of the
equation of the cone at the image of `z`, and conversely.
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S Y : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier}
  {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
    (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
  {B : Type*} [Category* B] (H : Bᵒᵖ ⥤ AddCommGrpCat.{1}) (π : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (G : X.toSchPseudofunctor.CoGrothendieck ⥤ B) (Q : Y.toSchPseudofunctor.CoGrothendieck ⥤ B)
  (h : Q ≅ Pseudofunctor.CoGrothendieck.map π ⋙ G) (z : Y.toSchPseudofunctor.CoGrothendieck) (cl : H.obj (op (Q.obj z)))

/-- Let a point of the normal cone of a chart have a class which is, up to an isomorphism, the class of the
restriction of `z` along `f`, and suppose that such equalities are given by local solutions of the equation of the
cone. Then the equation of the cone at the image of `z` can be solved locally over the source of `f`. -/
theorem conePointSieve_pullback_mem_of_class [G.Full] [G.Faithful]
    (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map π).obj z))) {T : Scheme.{0}} (f : T ⟶ z.base)
    {c : RelativeConeEmbeddingChart p} {n : ℕ} {w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)}
    {s : Fin n → N.carrier.val.obj (op c.point)} (hG : Good c n w s) (u : T ⟶ c.U)
    (ν : letI := c.isClosedImmersion; Over.mk u ⟶ Over.mk c.i.normalConeToBase)
    {o : B} (clo : H.obj (op o)) (κ : o ≅ G.obj (c.pointAt u))
    (hK : letI := c.isClosedImmersion
      ∀ (ξ : o ⟶ Q.obj z) (ζ : c.pointAt u ⟶ (Pseudofunctor.CoGrothendieck.map π).obj z),
      ξ ≫ h.hom.app z = κ.hom ≫ G.map ζ → (clo = H.map ξ.op cl ↔
        ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f' : T' ⟶ T), R f' →
          ∃ a : N₀.carrier.val.obj (op (restrictPoint (c.pointAt u) f')),
            δ.val.app (op (restrictPoint (c.pointAt u) f')) a = N.carrier.val.map (restrictPointMap (c.pointAt u) f').op
              (-(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
                  X.isGroupoid)).obj.obj (op (c.pointAt u)) from normalConeSectionValue c.i (Over.mk u) ν (w k)) •
                (show N.carrier.val.obj (op (c.pointAt u)) from N.carrier.val.map (c.pointAtHom u).op (s k))) -
                  (show N.carrier.val.obj (op (c.pointAt u)) from N.carrier.val.map ζ.op m))))
    (ρ : o ≅ Q.obj (restrictPoint z f)) (hρ : clo = H.map ρ.hom.op (H.map (Q.map (restrictPointMap z f)).op cl)) :
    (conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map π).obj z) m).pullback f ∈ Scheme.fppfTopology T := by
  letI := c.isClosedImmersion
  let ψ : c.pointAt u ≅ (Pseudofunctor.CoGrothendieck.map π).obj (restrictPoint z f) :=
    G.preimageIso (κ.symm ≪≫ ρ ≪≫ h.app (restrictPoint z f))
  let ζ : c.pointAt u ⟶ (Pseudofunctor.CoGrothendieck.map π).obj z :=
    ψ.hom ≫ (Pseudofunctor.CoGrothendieck.map π).map (restrictPointMap z f)
  have hψ' : G.map ψ.hom = κ.inv ≫ ρ.hom ≫ h.hom.app (restrictPoint z f) := G.map_preimage _
  have hζ : (ρ.hom ≫ Q.map (restrictPointMap z f)) ≫ h.hom.app z = κ.hom ≫ G.map ζ := by
    rw [G.map_comp, hψ', Category.assoc, h.hom.naturality]
    simp
  obtain ⟨R, hR, hl⟩ := (hK _ ζ hζ).1 (hρ.trans (by rw [op_comp, H.map_comp]; rfl))
  have h₁ : (conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map π).obj z) m).pullback ζ.base ∈
      Scheme.fppfTopology T := by
    refine Scheme.fppfTopology.superset_covering (fun T' f' hf' => ?_) hR
    obtain ⟨a, ha⟩ := hl f' hf'
    have h₂ := conePointEquationAt_of_lift (φ := c.pointAtHom u) ν (restrictPointMap (c.pointAt u) f') a ha
    exact conePointSieve_of_hom (restrictPointMap (c.pointAt u) f' ≫ ζ) (m := m) hG
      (φ := restrictPointMap (c.pointAt u) f' ≫ c.pointAtHom u) (by
        rw [op_comp, PresheafOfModules.map_comp_apply]; exact h₂)
  have : IsIso ψ.hom.base := inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.forget _).map ψ.hom))
  refine (Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := ψ.hom.base)).1 ?_
  exact (congrArg (· ∈ Scheme.fppfTopology T) (Sieve.pullback_comp (f := f) (g := ψ.hom.base)
    (conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map π).obj z) m))).mp h₁

/-- If the equation of the cone at the image of `z` can be solved after restriction along `f`, then there is a point
of the normal cone of a chart whose class is, up to an isomorphism, the class of the restriction of `z` along `f`,
whenever such equalities are given by local solutions of the equation of the cone. -/
theorem exists_class_of_conePointSieve
    (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map π).obj z))) {T : Scheme.{0}} (f : T ⟶ z.base)
    (hf : conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map π).obj z) m f) :
    ∃ (c : RelativeConeEmbeddingChart p) (n : ℕ) (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → N.carrier.val.obj (op c.point)) (_ : Good c n w s) (u : T ⟶ c.U)
      (ν : letI := c.isClosedImmersion; Over.mk u ⟶ Over.mk c.i.normalConeToBase),
      letI := c.isClosedImmersion
      ∀ {o : B} (clo : H.obj (op o)) (κ : o ≅ G.obj (c.pointAt u))
        (_ : ∀ (ξ : o ⟶ Q.obj z) (ζ : c.pointAt u ⟶ (Pseudofunctor.CoGrothendieck.map π).obj z),
          ξ ≫ h.hom.app z = κ.hom ≫ G.map ζ → (clo = H.map ξ.op cl ↔
            ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f' : T' ⟶ T), R f' →
              ∃ a : N₀.carrier.val.obj (op (restrictPoint (c.pointAt u) f')),
                δ.val.app (op (restrictPoint (c.pointAt u) f')) a = N.carrier.val.map (restrictPointMap (c.pointAt u) f').op
                  (-(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
                      X.isGroupoid)).obj.obj (op (c.pointAt u)) from normalConeSectionValue c.i (Over.mk u) ν (w k)) •
                    (show N.carrier.val.obj (op (c.pointAt u)) from N.carrier.val.map (c.pointAtHom u).op (s k))) -
                      (show N.carrier.val.obj (op (c.pointAt u)) from N.carrier.val.map ζ.op m)))),
        ∃ ρ : o ≅ Q.obj (restrictPoint z f), clo = H.map ρ.hom.op (H.map (Q.map (restrictPointMap z f)).op cl) := by
  obtain ⟨c, n, w, s, hG, φ, h₀⟩ := (conePointSieve_apply (x := (Pseudofunctor.CoGrothendieck.map π).obj z) f).1 hf
  letI := c.isClosedImmersion
  obtain ⟨σ, hσ, -⟩ := c.exists_pointAt_iso φ
  obtain ⟨j, hj, -⟩ := exists_restrictPoint_iso ((Pseudofunctor.CoGrothendieck.map π).map (restrictPointMap z f))
  have h₁ := h₀.restrict σ.hom
  rw [hσ, ← PresheafOfModules.map_comp_apply, ← op_comp] at h₁
  obtain ⟨ν, a, ha⟩ := (conePointEquationAt_iff c w δ s _ _).1 h₁
  refine ⟨c, n, w, s, hG, c.pointBase φ, ν, fun {o} clo κ hK => ?_⟩
  let ρ : o ≅ Q.obj (restrictPoint z f) := κ ≪≫ G.mapIso (σ ≪≫ j) ≪≫ (h.app (restrictPoint z f)).symm
  refine ⟨ρ, ?_⟩
  have hζ : (ρ.hom ≫ Q.map (restrictPointMap z f)) ≫ h.hom.app z = κ.hom ≫ G.map (σ.hom ≫
      restrictPointMap ((Pseudofunctor.CoGrothendieck.map π).obj z) f) := by
    have e₁ : σ.hom ≫ restrictPointMap ((Pseudofunctor.CoGrothendieck.map π).obj z) f =
        (σ ≪≫ j).hom ≫ (Pseudofunctor.CoGrothendieck.map π).map (restrictPointMap z f) :=
      (congrArg (σ.hom ≫ ·) hj.symm).trans (Category.assoc _ _ _).symm
    rw [e₁, G.map_comp, Category.assoc, h.hom.naturality]
    simp [ρ]
  refine ((hK _ _ hζ).2 ⟨⊤, Scheme.fppfTopology.top_mem _, fun T' f' _ => ⟨show N₀.carrier.val.obj
    (op (restrictPoint (c.pointAt (c.pointBase φ)) f')) from N₀.carrier.val.map
      (restrictPointMap (c.pointAt (c.pointBase φ)) f').op a, ?_⟩⟩).trans (by rw [op_comp, H.map_comp]; rfl)
  exact (PresheafOfModules.naturality_apply δ.val (restrictPointMap (c.pointAt (c.pointBase φ)) f').op a).trans
    (congrArg (N.carrier.val.map (restrictPointMap (c.pointAt (c.pointBase φ)) f').op) ha)

end HodgeAtoms.Stack
