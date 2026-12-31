module

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_natural
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections

public noncomputable section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms

/-- Comparison isomorphisms of line bundles which compose act on sections by the two pullbacks in
turn. -/
theorem invertibleSheaf_comp_app {X₁ X₂ X₃ : Scheme.{0}} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃)
    (L₃ : InvertibleSheaf X₃) (L₂ : InvertibleSheaf X₂) (L₁ : InvertibleSheaf X₁)
    (θ₂ : (InvertibleSheaf.pullback u₂).obj L₃ ≅ L₂)
    (θ₁ : (InvertibleSheaf.pullback u₁).obj L₂ ≅ L₁)
    (θ : (InvertibleSheaf.pullback (u₁ ≫ u₂)).obj L₃ ≅ L₁)
    (h : θ = ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃).symm ≪≫
      (InvertibleSheaf.pullback u₁).mapIso θ₂ ≪≫ θ₁) (w : Γ(L₃.obj, ⊤)) :
    (Scheme.Modules.Hom.app θ₁.hom.hom ⊤) (u₁.pullbackSectionsLE L₂.obj ⊤ ⊤ le_rfl
        ((Scheme.Modules.Hom.app θ₂.hom.hom ⊤) (u₂.pullbackSectionsLE L₃.obj ⊤ ⊤ le_rfl w))) =
      (Scheme.Modules.Hom.app θ.hom.hom ⊤)
        ((u₁ ≫ u₂).pullbackSectionsLE L₃.obj ⊤ ⊤ le_rfl w) := by
  have h1 : (InvertibleSheaf.pullbackComp u₁ u₂).hom.app L₃ ≫ θ.hom =
      (InvertibleSheaf.pullback u₁).map θ₂.hom ≫ θ₁.hom := by
    rw [h]
    simp
  have h2 : (Scheme.Modules.pullbackComp u₁ u₂).hom.app L₃.obj ≫ θ.hom.hom =
      (Scheme.Modules.pullback u₁).map θ₂.hom.hom ≫ θ₁.hom.hom := by
    have h3 := congrArg (fun z => z.hom) h1
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_hom_app_hom,
      InvertibleSheaf.pullback_map, Category.assoc] at h3
    exact h3
  have h4 := congrArg (fun z => (Scheme.Modules.Hom.app z ⊤)
    (u₁.pullbackSectionsLE ((Scheme.Modules.pullback u₂).obj L₃.obj) ⊤ ⊤ le_rfl
      (u₂.pullbackSectionsLE L₃.obj ⊤ ⊤ le_rfl w))) h2
  dsimp only at h4
  refine Eq.trans ?_ (h4.symm.trans ?_)
  · exact congrArg (Scheme.Modules.Hom.app θ₁.hom.hom ⊤)
      (Scheme.Hom.pullbackSectionsLE_naturality u₁ ((Scheme.Modules.pullback u₂).obj L₃.obj) ⊤ ⊤
        le_rfl θ₂.hom.hom _).symm
  · exact congrArg (Scheme.Modules.Hom.app θ.hom.hom ⊤)
      (HilbertGraph.pullbackComp_hom_app_pullbackSectionsLE u₁ u₂ L₃.obj w)

/-- The total space of a pointed prestable family over a scheme over the base. -/
abbrev familyOver {S : Scheme.{0}} {B : Over S} {n : ℕ} (C : PointedPrestableFamily B.left n) :
    Over S := Over.mk (C.toBase ≫ B.hom)

/-- For a linearized cube of a line bundle on the target, the polarizations of two marked families
of maps are identified along every cartesian map of families under which the maps to the target
agree up to the action of a point of the group, and these identifications compose. -/
theorem exists_polarizationTwist {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {Y : Scheme.{0}} (p : Y ⟶ S) [ModObj G (Over.mk p)] (H : InvertibleSheaf Y) (n : ℕ)
    (lin : CoherentLinearizationGeneral (G := G) p
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H).obj) :
    ∃ τ : ∀ {B B' : Over S} (C : PointedPrestableFamily B.left n)
        (C' : PointedPrestableFamily B'.left n) (b : B' ⟶ B) (k : familyOver C' ⟶ familyOver C)
        (_sq : IsPullback k.left C'.toBase C.toBase b.left)
        (_hm : ∀ i, C'.marking i ≫ k.left = b.left ≫ C.marking i)
        (g : familyOver C' ⟶ G) (x : familyOver C ⟶ Over.mk p) (y : familyOver C' ⟶ Over.mk p),
        g • (k ≫ x) = y →
          ((Scheme.Modules.pullback k.left).obj (stableMapPolarization C x.left H).obj ≅
            (stableMapPolarization C' y.left H).obj),
      ∀ {B B' B'' : Over S} (C : PointedPrestableFamily B.left n)
        (C' : PointedPrestableFamily B'.left n) (C'' : PointedPrestableFamily B''.left n)
        (b : B' ⟶ B) (k : familyOver C' ⟶ familyOver C) (sq) (hm) (g : familyOver C' ⟶ G)
        (x : familyOver C ⟶ Over.mk p) (y : familyOver C' ⟶ Over.mk p) (h : g • (k ≫ x) = y)
        (b' : B'' ⟶ B') (k' : familyOver C'' ⟶ familyOver C') (sq') (hm')
        (g' : familyOver C'' ⟶ G) (z : familyOver C'' ⟶ Over.mk p) (h' : g' • (k' ≫ y) = z)
        (b'' : B'' ⟶ B) (k'' : familyOver C'' ⟶ familyOver C) (sq'') (hm'')
        (g'' : familyOver C'' ⟶ G) (h'' : g'' • (k'' ≫ x) = z)
        (_hb : b' ≫ b = b'') (_hk : k' ≫ k = k'') (_hg : g' * (k' ≫ g) = g'')
        (s : Γ((stableMapPolarization C x.left H).obj, ⊤)),
        (τ C C'' b'' k'' sq'' hm'' g'' x z h'').hom.app ⊤
            (k''.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl s) =
          (τ C' C'' b' k' sq' hm' g' y z h').hom.app ⊤ (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl
            ((τ C C' b k sq hm g x y h).hom.app ⊤ (k.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl s))) := by
  obtain ⟨L, laws, nat⟩ := framePolarizationNatural p H n lin
  let φ {B B' : Over S} (C : PointedPrestableFamily B.left n)
      (C' : PointedPrestableFamily B'.left n) (b : B' ⟶ B) (k : familyOver C' ⟶ familyOver C)
      (sq : IsPullback k.left C'.toBase C.toBase b.left)
      (hm : ∀ i, C'.marking i ≫ k.left = b.left ≫ C.marking i)
      (x : familyOver C ⟶ Over.mk p) :
      (Scheme.Modules.pullback k.left).obj (stableMapPolarization C x.left H).obj ≅
        (stableMapPolarization C' (k ≫ x).left H).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C x.left H)).symm ≪≫
      (SheafOfModules.isInvertible C'.total).ι.mapIso
        (stableMapPolarizationPullbackIso C C' sq hm (f := x.left) (f' := (k ≫ x).left) rfl H)
  have φhom {B B' : Over S} (C : PointedPrestableFamily B.left n)
      (C' : PointedPrestableFamily B'.left n) (b : B' ⟶ B) (k : familyOver C' ⟶ familyOver C)
      (sq : IsPullback k.left C'.toBase C.toBase b.left)
      (hm : ∀ i, C'.marking i ≫ k.left = b.left ≫ C.marking i)
      (x : familyOver C ⟶ Over.mk p) : (φ C C' b k sq hm x).hom =
        eqToHom (InvertibleSheaf.pullback_obj_obj k.left (stableMapPolarization C x.left H)).symm ≫
          (stableMapPolarizationPullbackIso C C' sq hm (f := x.left) (f' := (k ≫ x).left) rfl
            H).hom.hom := rfl
  have φcomp {B B' B'' : Over S} (C : PointedPrestableFamily B.left n)
      (C' : PointedPrestableFamily B'.left n) (C'' : PointedPrestableFamily B''.left n)
      (b : B' ⟶ B) (k : familyOver C' ⟶ familyOver C) (sq) (hm)
      (b' : B'' ⟶ B') (k' : familyOver C'' ⟶ familyOver C') (sq') (hm') (sq'') (hm'')
      (x : familyOver C ⟶ Over.mk p) (s : Γ((stableMapPolarization C x.left H).obj, ⊤)) :
      (φ C' C'' b' k' sq' hm' (k ≫ x)).hom.app ⊤ (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl
          ((φ C C' b k sq hm x).hom.app ⊤ (k.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl s))) =
        (φ C C'' (b' ≫ b) (k' ≫ k) sq'' hm'' x).hom.app ⊤
          ((k' ≫ k).left.pullbackSectionsLE _ ⊤ ⊤ le_rfl s) :=
    invertibleSheaf_comp_app k'.left k.left (stableMapPolarization C x.left H)
      (stableMapPolarization C' (k ≫ x).left H) (stableMapPolarization C'' (k' ≫ k ≫ x).left H)
      _ _ _ (stableMapPolarizationPullbackIso_comp C C' C'' sq hm rfl sq' hm' rfl H) s
  refine ⟨fun {B B'} C C' b k sq hm g x y h =>
    φ C C' b k sq hm x ≪≫ (L B' C' g (k ≫ x) y h).symm, ?_⟩
  intro B B' B'' C C' C'' b k sq hm g x y h b' k' sq' hm' g' z h' b'' k'' sq'' hm'' g'' h''
    hb hk hg s
  subst hb hk hg
  have app₂ {X : Scheme.{0}} {M N K : X.Modules} (u : M ⟶ N) (v : N ⟶ K) (t : Γ(M, ⊤)) :
      (u ≫ v).app ⊤ t = v.app ⊤ (u.app ⊤ t) := by
    rw [Scheme.Modules.Hom.comp_app]
    exact AddCommGrpCat.comp_apply _ _ _
  have inv₁ {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (t : Γ(N, ⊤)) :
      e.hom.app ⊤ (e.inv.app ⊤ t) = t := by
    rw [← app₂, e.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have inv₂ {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (t : Γ(M, ⊤)) :
      e.inv.app ⊤ (e.hom.app ⊤ t) = t := by
    rw [← app₂, e.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  let e₁ := L B' C' g (k ≫ x) y h
  have hr : (k' ≫ g) • (k' ≫ k ≫ x) = k' ≫ y := by rw [← ModObj.comp_smul, h]
  let e₂ := L B'' C'' (k' ≫ g) (k' ≫ k ≫ x) (k' ≫ y) hr
  let e₃ := L B'' C'' g' (k' ≫ y) z h'
  let t := (φ C C' b k sq hm x).hom.app ⊤ (k.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl s)
  have hnat : (φ C' C'' b' k' sq' hm' (k ≫ x)).hom.app ⊤
      (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl t) =
      e₂.hom.app ⊤ ((φ C' C'' b' k' sq' hm' y).hom.app ⊤
        (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl (e₁.inv.app ⊤ t))) := by
    have h₁ := nat B' B'' C' C'' b' k' sq' hm' g (k ≫ x) y h (k' ≫ g) (k' ≫ k ≫ x) (k' ≫ y) hr
      rfl rfl rfl
    have h₂ : (Scheme.Modules.pullback k'.left).map e₁.hom ≫
        (φ C' C'' b' k' sq' hm' (k ≫ x)).hom =
        (φ C' C'' b' k' sq' hm' y).hom ≫ e₂.hom := by
      rw [φhom, φhom, Category.assoc]
      exact h₁
    have h₃ := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
      (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl (e₁.inv.app ⊤ t))) h₂
    dsimp only at h₃
    rw [app₂, app₂, HilbertGraph.pullbackSectionsLE_map_top, inv₁] at h₃
    exact h₃
  have hcoc : (L B'' C'' (g' * (k' ≫ g)) ((k' ≫ k) ≫ x) z h'').inv = e₂.inv ≫ e₃.inv := by
    have h₁ := (laws B'' C'').1 g' (k' ≫ g) (k' ≫ k ≫ x) (k' ≫ y) z hr h' h''
    refine (Iso.inv_eq_inv (L B'' C'' (g' * (k' ≫ g)) ((k' ≫ k) ≫ x) z h'') (e₃ ≪≫ e₂)).mpr h₁
  have tr_app {X : Scheme.{0}} {M N K : X.Modules} (u : M ≅ N) (v : K ≅ N) (t : Γ(M, ⊤)) :
      (u ≪≫ v.symm).hom.app ⊤ t = v.inv.app ⊤ (u.hom.app ⊤ t) := app₂ u.hom v.inv t
  have hcoc' (t) : (L B'' C'' (g' * (k' ≫ g)) ((k' ≫ k) ≫ x) z h'').inv.app ⊤ t =
      e₃.inv.app ⊤ (e₂.inv.app ⊤ t) :=
    (congrArg (fun q => Scheme.Modules.Hom.app q ⊤ t) hcoc).trans (app₂ _ _ t)
  refine (tr_app (φ C C'' (b' ≫ b) (k' ≫ k) sq'' hm'' x)
    (L B'' C'' (g' * (k' ≫ g)) ((k' ≫ k) ≫ x) z h'') _).trans ((hcoc' _).trans ?_)
  refine Eq.trans ?_ (tr_app (φ C' C'' b' k' sq' hm' y) e₃ _).symm
  refine congrArg (fun t => e₃.inv.app ⊤ t) ?_
  refine Eq.trans ?_ (congrArg (fun t => (φ C' C'' b' k' sq' hm' y).hom.app ⊤
    (k'.left.pullbackSectionsLE _ ⊤ ⊤ le_rfl t)) (tr_app (φ C C' b k sq hm x) e₁ _)).symm
  refine (congrArg (fun t => e₂.inv.app ⊤ t)
    ((φcomp C C' C'' b k sq hm b' k' sq' hm' sq'' hm'' x s).symm.trans hnat)).trans ?_
  exact inv₂ e₂ _

end HodgeAtoms
