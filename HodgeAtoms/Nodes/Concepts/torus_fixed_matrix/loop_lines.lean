module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.HilbertGraph
open scoped Bicategory MonObj Obj

namespace HodgeAtoms

/-- A global frame of a sheaf of modules gives a basis of its global sections. -/
theorem exists_basis_of_freeIso {W : Scheme.{0}} (V : W.Modules) {I : Type} [Finite I]
    (φ : SheafOfModules.free (R := W.ringCatSheaf) I ≅ V) :
    ∃ b : Module.Basis I Γ(W, ⊤) Γ(V, ⊤), ∀ i, b i = (Scheme.Modules.Hom.app (X := W) φ.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := W.sheaf) I (op ⊤) i) := by
  let F : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
  let φ' : F ≅ V := φ
  have hi : IsIso φ'.hom := φ'.isIso_hom
  let b' : Module.Basis I Γ(W, ⊤) Γ(F, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := W.sheaf) I (op ⊤)
  let l : Γ(F, ⊤) →ₗ[Γ(W, ⊤)] Γ(V, ⊤) :=
    { toFun := fun x => (Scheme.Modules.Hom.app φ'.hom ⊤) x
      map_add' := fun x y => map_add (Scheme.Modules.Hom.app φ'.hom ⊤).hom x y
      map_smul' := fun r x => Scheme.Modules.Hom.app_smul φ'.hom r x }
  have hl : Function.Bijective l :=
    ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app φ'.hom ⊤)
  exact ⟨b'.map (LinearEquiv.ofBijective l hl), fun i => Module.Basis.map_apply _ _ _⟩

/-- A frame of the restriction of a direct image to an open, carried to a family whose base maps
into the open. -/
theorem exists_frame_of_factor {C W C' W' : Scheme.{0}} {π : C ⟶ W} {π' : C' ⟶ W'} {g : W' ⟶ W}
    {k : C' ⟶ C} (sq : CommSq k π' π g) {M : C.Modules} {N : C'.Modules}
    (θ : (Scheme.Modules.pullback k).obj M ≅ N)
    (hbc : IsIso ((Scheme.Modules.pushforwardBaseChange sq).app M)) (U : W.Opens) {I : Type}
    [Finite I] (φ : SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
      (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward π).obj M))
    (l : W' ⟶ U.toScheme) (hl : l ≫ U.ι = g) :
    Nonempty (SheafOfModules.free (R := W'.ringCatSheaf) I ≅
      (Scheme.Modules.pushforward π').obj N) :=
  haveI := hbc
  ⟨(SheafOfModules.pullbackObjFreeIso l.toRingCatSheafHom I).symm ≪≫
    (Scheme.Modules.pullback l).mapIso φ ≪≫
    (Scheme.Modules.pullbackComp l U.ι).app _ ≪≫
    (Scheme.Modules.pullbackCongr hl).app _ ≪≫
    @asIso _ _ _ _ ((Scheme.Modules.pushforwardBaseChange sq).app M) hbc ≪≫
    (Scheme.Modules.pushforward π').mapIso θ⟩

/-- Pullback of global sections along a map of families is semilinear over the map of bases. -/
theorem pullbackSection_smul_of_commSq {C W C' W' : Scheme.{0}} {π : C ⟶ W} {π' : C' ⟶ W'}
    {g : W' ⟶ W} {k : C' ⟶ C} (sq : CommSq k π' π g) {M : C.Modules} {N : C'.Modules}
    (θ : (Scheme.Modules.pullback k).obj M ⟶ N) (r : Γ(W, ⊤))
    (s : Γ((Scheme.Modules.pushforward π).obj M, ⊤)) :
    (θ.app ⊤ (k.pullbackSectionsLE M ⊤ ⊤ le_rfl
        (show Γ(M, ⊤) from (r • s : Γ((Scheme.Modules.pushforward π).obj M, ⊤)))) :
          Γ((Scheme.Modules.pushforward π').obj N, ⊤)) =
      g.appTop.hom r • (show Γ((Scheme.Modules.pushforward π').obj N, ⊤) from
        θ.app ⊤ (k.pullbackSectionsLE M ⊤ ⊤ le_rfl (show Γ(M, ⊤) from s))) := by
  have h : k.appTop.hom (π.appTop.hom r) = π'.appTop.hom (g.appTop.hom r) := by
    have e := congrArg Scheme.Hom.appTop sq.w
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at e
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) r
  have h₁ := (k.pullbackSectionsLE M ⊤ ⊤ le_rfl).map_smulₛₗ (π.appTop.hom r) (show Γ(M, ⊤) from s)
  have h₂ : (k.appLE ⊤ ⊤ le_rfl).hom (π.appTop.hom r) = π'.appTop.hom (g.appTop.hom r) := by
    rw [← h]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app (f := k))) _
  refine (congrArg (θ.app ⊤) (h₁.trans (congrArg (· • _) h₂))).trans ?_
  exact Scheme.Modules.Hom.app_smul θ _ _

set_option genInjectivity false in
set_option genSizeOf false in
/-- Sheaves on families over the bases of the objects of the total category of an action, with
functorial comparison maps, whose direct images commute with base change, are locally free, and
detect automorphisms with given label. -/
structure LoopLines {S : Scheme.{0}} {T : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) where
  /-- The total space of the family. -/
  C : A.action.Grothendieck → Scheme.{0}
  /-- The projection of the family. -/
  π : ∀ P : A.action.Grothendieck, C P ⟶ P.base.base.unop.left
  /-- The sheaf on the family. -/
  D : ∀ P, (C P).Modules
  /-- The map of families of an arrow. -/
  c : ∀ {P P' : A.action.Grothendieck}, (P ⟶ P') → (C P' ⟶ C P)
  /-- The map of families covers the map of bases. -/
  sq : ∀ {P P' : A.action.Grothendieck} (m : P ⟶ P'),
    CommSq (c m) (π P') (π P) m.base.base.unop.left
  /-- The comparison of sheaves of an arrow. -/
  θ : ∀ {P P' : A.action.Grothendieck} (m : P ⟶ P'),
    (Scheme.Modules.pullback (c m)).obj (D P) ≅ D P'
  /-- The comparison of an identity. -/
  θ_id : ∀ (P : A.action.Grothendieck) (s : Γ(D P, ⊤)),
    (θ (𝟙 P)).hom.app ⊤ ((c (𝟙 P)).pullbackSectionsLE (D P) ⊤ ⊤ le_rfl s) = s
  /-- The comparison of a composite. -/
  θ_comp : ∀ {P P' P'' : A.action.Grothendieck} (m : P ⟶ P') (m' : P' ⟶ P'') (s : Γ(D P, ⊤)),
    (θ (m ≫ m')).hom.app ⊤ ((c (m ≫ m')).pullbackSectionsLE (D P) ⊤ ⊤ le_rfl s) =
      (θ m').hom.app ⊤ ((c m').pullbackSectionsLE (D P') ⊤ ⊤ le_rfl
        ((θ m).hom.app ⊤ ((c m).pullbackSectionsLE (D P) ⊤ ⊤ le_rfl s)))
  /-- Direct images commute with base change. -/
  baseChange : ∀ {P P' : A.action.Grothendieck} (m : P ⟶ P'),
    IsIso ((Scheme.Modules.pushforwardBaseChange (sq m)).app (D P))
  /-- Direct images are locally free. -/
  free_local : ∀ (P : A.action.Grothendieck) (y : P.base.base.unop.left),
    ∃ (U : P.base.base.unop.left.Opens) (n : ℕ), y ∈ U ∧
      Nonempty (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n) ≅
        (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward (π P)).obj (D P)))
  /-- An automorphism with trivial label fixing a frame is the identity. -/
  rigid : ∀ (P : A.action.Grothendieck) {n : ℕ}
    (φ : SheafOfModules.free (R := P.base.base.unop.left.ringCatSheaf) (Fin n) ≅
      (Scheme.Modules.pushforward (π P)).obj (D P)) (m : P ⟶ P), m.base = 𝟙 _ →
    (∀ i, (θ m).hom.app ⊤ ((c m).pullbackSectionsLE (D P) ⊤ ⊤ le_rfl
        ((Scheme.Modules.Hom.app φ.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := P.base.base.unop.left.sheaf) (Fin n) (op ⊤) i))) =
      (Scheme.Modules.Hom.app φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := P.base.base.unop.left.sheaf) (Fin n) (op ⊤) i)) →
    m = 𝟙 P

/-- Global sections of a functorial system of sheaves. -/
def LoopLines.toLoopSections {S : Scheme.{0}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} (L : LoopLines A) :
    LoopSections A where
  E P := Γ((Scheme.Modules.pushforward (L.π P)).obj (L.D P), ⊤)
  tr {P P'} m := AddMonoidHom.mk' (fun s => (show Γ((Scheme.Modules.pushforward (L.π P')).obj
      (L.D P'), ⊤) from (L.θ m).hom.app ⊤ ((L.c m).pullbackSectionsLE (L.D P) ⊤ ⊤ le_rfl
        (show Γ(L.D P, ⊤) from s)))) fun s t =>
    (congrArg ((L.θ m).hom.app ⊤)
      (map_add ((L.c m).pullbackSectionsLE (L.D P) ⊤ ⊤ le_rfl) (show Γ(L.D P, ⊤) from s)
        (show Γ(L.D P, ⊤) from t))).trans (map_add ((L.θ m).hom.app ⊤).hom _ _)
  tr_smul m r s := pullbackSection_smul_of_commSq (L.sq m) (L.θ m).hom r s
  tr_id P s := L.θ_id P s
  tr_comp m m' s := L.θ_comp m m' s
  IsFrame P n e := ∃ φ : SheafOfModules.free (R := P.base.base.unop.left.ringCatSheaf) (Fin n) ≅
      (Scheme.Modules.pushforward (L.π P)).obj (L.D P),
    ∀ i, (Scheme.Modules.Hom.app φ.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := P.base.base.unop.left.sheaf) (Fin n) (op ⊤) i) = e i
  frame_basis P n e := by
    rintro ⟨φ, hφ⟩
    obtain ⟨b, hb⟩ := exists_basis_of_freeIso _ φ
    exact ⟨b, fun i => (hb i).trans (hφ i)⟩
  frame_tr {P P'} m n e := by
    rintro ⟨φ, hφ⟩
    refine ⟨pulledFrame (L.sq m) (L.θ m) φ (L.baseChange m), fun i => ?_⟩
    refine (pulledFrame_app_freeBasis (L.sq m) (L.θ m) φ (L.baseChange m) i).trans ?_
    exact congrArg (fun s => (L.θ m).hom.app ⊤
      ((L.c m).pullbackSectionsLE (L.D P) ⊤ ⊤ le_rfl s)) (hφ i)
  frame_local P y := by
    obtain ⟨U, n, hy, ⟨φ⟩⟩ := L.free_local P y
    refine ⟨U, n, hy, fun P' m => ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨φ'⟩ := exists_frame_of_factor (L.sq m) (L.θ m) (L.baseChange m) U φ k hk
    exact ⟨_, φ', fun _ => rfl⟩
  rigid P n e := by
    rintro ⟨φ, hφ⟩ m m' _ hmm h
    have : ∀ x, IsGroupoid (A.action.obj x) := fun ⟨x⟩ => action_fiber_isGroupoid A X.property.1 x
    obtain ⟨w, ⟨hw, hmw⟩, -⟩ := Stack.groth_existsUnique_factor m m' (𝟙 P.base)
      ((Category.comp_id _).trans hmm)
    have hw' : w = 𝟙 P := by
      refine L.rigid P (pulledFrame (L.sq m) (L.θ m) φ (L.baseChange m)) w hw fun i => ?_
      have hi := pulledFrame_app_freeBasis (L.sq m) (L.θ m) φ (L.baseChange m) i
      rw [hφ i] at hi
      have hc := L.θ_comp m w (e i)
      rw [hmw] at hc
      refine (congrArg (fun s => (L.θ w).hom.app ⊤
        ((L.c w).pullbackSectionsLE (L.D P) ⊤ ⊤ le_rfl s)) hi).trans ?_
      exact hc.symm.trans ((h i).symm.trans hi.symm)
    rw [← hmw, hw', Category.comp_id]

end HodgeAtoms
