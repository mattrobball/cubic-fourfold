module

public import HodgeAtoms.Nodes.«def».analytic_line_linearization
import HodgeAtoms.Nodes.«def».analytic_line_linearization.pullback_generator_multiple
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry Bundle Opposite
open scoped MonObj

namespace HodgeAtoms

universe u

/-- **Invariance of a section in frames.** Let `Φ` compare the pullbacks of `N` along `a` and `q`
and carry the pullback of a global section `σ` along `a` to its pullback along `q`. Let `t₁` and
`t₂` be frames of `N` over `V₁` and `V₂`, and let `z` be a morphism to the source of `a` and `q`.
If `c` times the pullback along `z` of the image under `Φ` of the second generator is the
coordinate of `σ` in the first frame times the pullback of the first generator, then `c` is the
pullback of the coordinate of `σ` in the second frame. -/
theorem eq_coordinate_of_invariant_section {P W' W : Scheme.{u}} (a q : W' ⟶ W) (N : W.Modules)
    (Φ : (Scheme.Modules.pullback a).obj N ≅ (Scheme.Modules.pullback q).obj N) (σ : Γ(N, ⊤))
    (hσ : Φ.hom.app ⊤ (a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge σ) =
      q.pullbackSectionsLE N ⊤ ⊤ q.preimage_top.ge σ) {V₁ V₂ : W.Opens}
    (t₁ : SheafOfModules.free (R := W.ringCatSheaf.over V₁) PUnit ≅ N.over V₁)
    (t₂ : SheafOfModules.free (R := W.ringCatSheaf.over V₂) PUnit ≅ N.over V₂)
    (U : W'.Opens) (hUq : U ≤ q ⁻¹ᵁ V₁) (hUa : U ≤ a ⁻¹ᵁ V₂) (z : P ⟶ W') (hz : ⊤ ≤ z ⁻¹ᵁ U)
    (c : Γ(P, ⊤))
    (hc : c • z.pullbackSectionsLE ((Scheme.Modules.pullback q).obj N) U ⊤ hz
        (Φ.hom.app U (a.pullbackSectionsLE N V₂ U hUa
          (Scheme.Modules.trivializationGenerator N t₂))) =
      z.appLE U ⊤ hz (q.appLE V₁ U hUq (Scheme.Modules.trivializationCoordinate N t₁ (𝟙 V₁)
        (N.presheaf.map (homOfLE le_top).op σ))) •
        z.pullbackSectionsLE ((Scheme.Modules.pullback q).obj N) U ⊤ hz
          (q.pullbackSectionsLE N V₁ U hUq (Scheme.Modules.trivializationGenerator N t₁))) :
    c = z.appLE U ⊤ hz (a.appLE V₂ U hUa (Scheme.Modules.trivializationCoordinate N t₂ (𝟙 V₂)
        (N.presheaf.map (homOfLE le_top).op σ))) := by
  -- The section on a frame is its coordinate times the generator.
  have hgen {V : W.Opens}
      (t : SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ N.over V) :
      N.presheaf.map (homOfLE le_top).op σ =
        Scheme.Modules.trivializationCoordinate N t (𝟙 V) (N.presheaf.map (homOfLE le_top).op σ) •
          Scheme.Modules.trivializationGenerator N t := by
    have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator N t (𝟙 V)
      (N.presheaf.map (homOfLE le_top).op σ)
    rwa [op_id, N.presheaf.map_id, ConcreteCategory.id_apply] at h
  -- The pullbacks of the section to `U`.
  have hU : Φ.hom.app U (a.pullbackSectionsLE N V₂ U hUa (N.presheaf.map (homOfLE le_top).op σ)) =
      q.pullbackSectionsLE N V₁ U hUq (N.presheaf.map (homOfLE le_top).op σ) := by
    have h := congrArg (((Scheme.Modules.pullback q).obj N).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op) hσ
    rw [← Scheme.Modules.Hom.naturality_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE,
      Scheme.Hom.presheaf_map_pullbackSectionsLE] at h
    rw [Scheme.Hom.pullbackSectionsLE_map, Scheme.Hom.pullbackSectionsLE_map]
    exact h
  rw [hgen t₁, hgen t₂, map_smulₛₗ (a.pullbackSectionsLE N V₂ U hUa), Scheme.Modules.Hom.app_smul,
    map_smulₛₗ (q.pullbackSectionsLE N V₁ U hUq)] at hU
  have hz' := congrArg (z.pullbackSectionsLE ((Scheme.Modules.pullback q).obj N) U ⊤ hz) hU
  rw [map_smulₛₗ, map_smulₛₗ] at hz'
  have hcc := hc.trans hz'.symm
  -- The pullback of the second generator is a basis.
  let g := z.pullbackSectionsLE ((Scheme.Modules.pullback a).obj N) U ⊤ hz
    (a.pullbackSectionsLE N V₂ U hUa (Scheme.Modules.trivializationGenerator N t₂))
  have hcancel (r r' : Γ(P, ⊤)) (h : r • z.pullbackSectionsLE
      ((Scheme.Modules.pullback q).obj N) U ⊤ hz (Φ.hom.app U (a.pullbackSectionsLE N V₂ U hUa
          (Scheme.Modules.trivializationGenerator N t₂))) =
      r' • z.pullbackSectionsLE
      ((Scheme.Modules.pullback q).obj N) U ⊤ hz (Φ.hom.app U (a.pullbackSectionsLE N V₂ U hUa
          (Scheme.Modules.trivializationGenerator N t₂)))) : r = r' := by
    rw [← Scheme.Hom.pullbackSectionsLE_naturality, ← Scheme.Modules.Hom.app_smul,
      ← Scheme.Modules.Hom.app_smul] at h
    have hinj : r • g = r' • g :=
      (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback z).map Φ.hom).app ⊤)).injective h
    have h2 := congrArg (((Scheme.Modules.pullbackComp z a).hom.app N).app ⊤) hinj
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      Scheme.Hom.pullbackSectionsLE_comp_hom] at h2
    exact (existsUnique_smul_pullbackSectionsLE_trivializationGenerator (z ≫ a) N t₂
      (hz.trans (Set.preimage_mono hUa)) _).unique h2.symm rfl
  exact hcancel _ _ hcc

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A complex point lying over an open subset factors through it. -/
private theorem top_le_preimage_of_mem {Y : Over S} (w : ComplexPoint Y) {O : Y.left.Opens}
    (h : w.underlying ∈ O) : (⊤ : (S).Opens) ≤ w.left ⁻¹ᵁ O := by
  intro p _
  have hp : p = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ p _
  subst hp
  exact h

/-- The value of a function at a complex point is its pullback along the point. -/
private theorem inv_evaluate_eq_appLE {Y : Over S} (O : Y.left.Opens) (r : Γ(Y.left, O))
    (w : ComplexPoint Y) (h : (⊤ : (S).Opens) ≤ w.left ⁻¹ᵁ O) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (Point.evaluate O r w) =
      w.left.appLE O ⊤ h r := by
  have h' : w.underlying ∈ O := h trivial
  have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.germ_stalkClosedPointTo (f := w.left) O
      (show w.left (IsLocalRing.closedPoint ℂ) ∈ O from h'))) r
  have h3 : Point.evaluate O r w =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (w.left.appLE O ⊤ h r) := by
    rw [Point.evaluate, dite_eq_left h']
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply] at h2 ⊢
    exact h2
  rw [h3]
  exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _

/-- Pullbacks of functions along two morphisms with a given composite. -/
private theorem appLE_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)
    (hk : f ≫ g = k) (O : C.Opens) (V : B.Opens) (hV : V ≤ g ⁻¹ᵁ O) (hW : ⊤ ≤ f ⁻¹ᵁ V)
    (hO : ⊤ ≤ k ⁻¹ᵁ O) (r : Γ(C, O)) :
    f.appLE V ⊤ hW (g.appLE O V hV r) = k.appLE O ⊤ hO r := by
  subst hk
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.appLE_comp_appLE f g O V ⊤ hV hW)) r

/-- **Invariant algebraic sections are invariant analytic sections.** Let a linearization of the
invertible sheaf `L` under the torus carry the pullback of a global section `σ` along the action to
its pullback along the projection. If a section `s` of the topological line bundle of `L` has at
each point the value of `σ` in the preferred frame, then the analytic lift of the linearization
carries `s` to `s`. -/
theorem AnalyticLineLinearization.lift_section {Y : Scheme} (f : Y ⟶ S)
    (algebraicAction : ModObj T (Over.mk f)) (L : InvertibleSheaf Y)
    (lin : @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (A : AnalyticLineLinearization f algebraicAction L lin) (σ : Γ(L.obj, ⊤))
    (hσ : letI := algebraicAction
      let a := (ModObj.smul (M := T) (X := Over.mk f)).left
      let q := (snd T (Over.mk f)).left
      lin.pullbackIso.hom.app ⊤ (a.pullbackSectionsLE L.obj ⊤ ⊤ a.preimage_top.ge σ) =
        q.pullbackSectionsLE L.obj ⊤ ⊤ q.preimage_top.ge σ)
    (s : ∀ y : ComplexPoint (Over.mk f), (topologicalLineBundleOnPoints (Over.mk f) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber y)
    (hs : ∀ y : ComplexPoint (Over.mk f),
      let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
      let i := (topologicalLineBundleOnPoints (Over.mk f) L.obj frames).indexAt y
      (s y : ℂ) = Point.evaluate (frames.X i)
        (Scheme.Modules.trivializationCoordinate L.obj (frames.iso i) (𝟙 _)
          (L.obj.presheaf.map (homOfLE le_top).op σ)) y) :
    letI := algebraicAction
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk f)), A.lift t y (s y) = s (t • y) := by
  let _ := algebraicAction
  let _ : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro t y
  let frames := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let core := topologicalLineBundleOnPoints (Over.mk f) L.obj frames
  let a := (ModObj.smul (M := T) (X := Over.mk f)).left
  let q := (snd T (Over.mk f)).left
  let tPoint : ComplexPoint T :=
    toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let z : ComplexPoint (T ⊗ Over.mk f) := CartesianMonoidalCategory.lift tPoint y
  obtain ⟨hz, h⟩ := A.lift_eq t y (s y)
  have hzq : z.left ≫ q = y.left := by
    have h1 : z ≫ snd T (Over.mk f) = y := CartesianMonoidalCategory.lift_snd _ _
    exact congrArg Over.Hom.left h1
  have hza : z.left ≫ a = (t • y).left := by
    have h1 : z ≫ ModObj.smul (M := T) (X := Over.mk f) = t • y := by
      have ht : tPoint = ClosedPointAction.pointsEquiv.symm t := by
        have h0 : toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) := toUnit_unique _ _
        show toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t = _
        rw [h0, Category.id_comp]
      show CartesianMonoidalCategory.lift tPoint y ≫ ModObj.smul (M := T) (X := Over.mk f) = _
      rw [ht, ← CategoryTheory.Hom.smul_def]
      rfl
    exact congrArg Over.Hom.left h1
  have hy : (⊤ : (S).Opens) ≤ y.left ⁻¹ᵁ frames.X (core.indexAt y) :=
    top_le_preimage_of_mem y (core.mem_baseSet_at y)
  have hty : (⊤ : (S).Opens) ≤ (t • y).left ⁻¹ᵁ frames.X (core.indexAt (t • y)) :=
    top_le_preimage_of_mem (t • y) (core.mem_baseSet_at (t • y))
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (s y : ℂ) =
      z.left.appLE _ ⊤ hz (q.appLE (frames.X (core.indexAt y)) _ inf_le_left
        (Scheme.Modules.trivializationCoordinate L.obj (frames.iso (core.indexAt y)) (𝟙 _)
          (L.obj.presheaf.map (homOfLE le_top).op σ))) :=
    ((congrArg _ (hs y)).trans (inv_evaluate_eq_appLE _ _ y hy)).trans
      (appLE_comp_eq z.left q y.left hzq _ _ inf_le_left hz hy _).symm
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (s (t • y) : ℂ) =
      z.left.appLE _ ⊤ hz (a.appLE (frames.X (core.indexAt (t • y))) _ inf_le_right
        (Scheme.Modules.trivializationCoordinate L.obj (frames.iso (core.indexAt (t • y))) (𝟙 _)
          (L.obj.presheaf.map (homOfLE le_top).op σ))) :=
    ((congrArg _ (hs (t • y))).trans (inv_evaluate_eq_appLE _ _ (t • y) hty)).trans
      (appLE_comp_eq z.left a (t • y).left hza _ _ inf_le_right hz hty _).symm
  have h3 := eq_coordinate_of_invariant_section a q L.obj lin.pullbackIso σ hσ
    (frames.iso (core.indexAt y)) (frames.iso (core.indexAt (t • y))) _ inf_le_left inf_le_right
    z.left hz ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (A.lift t y (s y) : ℂ))
    (h.trans (congrArg (· • _) h1))
  exact (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective (h3.trans h2.symm)

end HodgeAtoms
