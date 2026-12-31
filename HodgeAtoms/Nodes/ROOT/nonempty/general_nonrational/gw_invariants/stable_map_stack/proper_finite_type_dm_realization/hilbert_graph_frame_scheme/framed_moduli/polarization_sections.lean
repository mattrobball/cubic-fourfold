module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

/-- An isomorphism of line bundles carried by the composition comparison of pullbacks acts on
sections by the two pullbacks in turn. -/
private theorem comp_app_of_eq {X₁ X₂ X₃ : Scheme.{0}} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃)
    (L₃ : InvertibleSheaf X₃) (L₂ : InvertibleSheaf X₂) (L₁ : InvertibleSheaf X₁)
    (θ₂ : (InvertibleSheaf.pullback u₂).obj L₃ ≅ L₂)
    (θ₁ : (InvertibleSheaf.pullback u₁).obj L₂ ≅ L₁)
    (θ : (InvertibleSheaf.pullback (u₁ ≫ u₂)).obj L₃ ≅ L₁)
    (h : θ = ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃).symm ≪≫
      (InvertibleSheaf.pullback u₁).mapIso θ₂ ≪≫ θ₁)
    (w : Γ((Scheme.Modules.pullback u₂).obj L₃.obj, ⊤)) :
    (Scheme.Modules.Hom.app θ₁.hom.hom ⊤) (u₁.pullbackSectionsLE L₂.obj ⊤ ⊤ u₁.preimage_top.ge
        ((Scheme.Modules.Hom.app θ₂.hom.hom ⊤) w)) =
      (Scheme.Modules.Hom.app θ.hom.hom ⊤)
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp u₁ u₂).hom.app L₃.obj) ⊤)
          (u₁.pullbackSectionsLE ((Scheme.Modules.pullback u₂).obj L₃.obj) ⊤ ⊤
            u₁.preimage_top.ge w)) := by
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
    (u₁.pullbackSectionsLE ((Scheme.Modules.pullback u₂).obj L₃.obj) ⊤ ⊤ u₁.preimage_top.ge w)) h2
  dsimp only at h4
  refine Eq.trans ?_ h4.symm
  exact congrArg (Scheme.Modules.Hom.app θ₁.hom.hom ⊤)
    (Scheme.Hom.pullbackSectionsLE_naturality u₁ ((Scheme.Modules.pullback u₂).obj L₃.obj) ⊤ ⊤
      u₁.preimage_top.ge θ₂.hom.hom w).symm

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- Pulling sections of the polarization back in two steps, with the comparison isomorphisms of
the polarization system, is the same as pulling them back along the composite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_sections"]
theorem polarization_pullbackIso_app {R S T : Over B} (a₁ : R ⟶ S) (a₂ : S ⟶ T) (a : R ⟶ T)
    (ha : a₁ ≫ a₂ = a) (z : MarkedMapObject Y.hom R.hom n) (y : MarkedMapObject Y.hom S.hom n)
    (x : MarkedMapObject Y.hom T.hom n)
    (u₁ : z.of.obj.curve.total ⟶ y.of.obj.curve.total)
    (u₂ : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (u : z.of.obj.curve.total ⟶ x.of.obj.curve.total) (hu : u₁ ≫ u₂ = u)
    (h_pb1 : IsPullback u₁ z.of.obj.curve.toBase y.of.obj.curve.toBase a₁.left)
    (h_mark1 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u₁ = a₁.left ≫ y.of.obj.curve.marking i)
    (h_f1 : u₁ ≫ (y.of.obj.map ≫ pullback.fst _ _) = (z.of.obj.map ≫ pullback.fst _ _))
    (h_pb2 : IsPullback u₂ y.of.obj.curve.toBase x.of.obj.curve.toBase a₂.left)
    (h_mark2 : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u₂ = a₂.left ≫ x.of.obj.curve.marking i)
    (h_f2 : u₂ ≫ (x.of.obj.map ≫ pullback.fst _ _) = (y.of.obj.map ≫ pullback.fst _ _))
    (h_pb : IsPullback u z.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u = a.left ≫ x.of.obj.curve.marking i)
    (h_f : u ≫ (x.of.obj.map ≫ pullback.fst _ _) = (z.of.obj.map ≫ pullback.fst _ _))
    (w : Γ((Scheme.Modules.pullback u₂).obj (pol.sheaf T x).obj, ⊤)) :
    (Scheme.Modules.Hom.app (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom ⊤)
        (u₁.pullbackSectionsLE (pol.sheaf S y).obj ⊤ ⊤ u₁.preimage_top.ge
          ((Scheme.Modules.Hom.app (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2).hom.hom ⊤) w)) =
      (Scheme.Modules.Hom.app (pol.pullbackIso a z x u h_pb h_mark h_f).hom.hom ⊤)
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hu).hom.app (pol.sheaf T x).obj) ⊤)
          ((Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackComp u₁ u₂).hom.app (pol.sheaf T x).obj) ⊤)
            (u₁.pullbackSectionsLE ((Scheme.Modules.pullback u₂).obj (pol.sheaf T x).obj) ⊤ ⊤
              u₁.preimage_top.ge w))) := by
  subst ha
  subst hu
  have h1 := comp_app_of_eq u₁ u₂ _ _ _ _ _ _
    (pol.pullbackIso_comp a₁ a₂ z y x u₁ u₂ h_pb1 h_mark1 h_f1 h_pb2 h_mark2 h_f2 h_pb h_mark h_f) w
  refine h1.trans (congrArg _ ?_)
  have h2 : (Scheme.Modules.pullbackCongr (rfl : u₁ ≫ u₂ = u₁ ≫ u₂)).hom.app (pol.sheaf T x).obj =
      𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
  rw [h2, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-- Pulling a global section of the polarization back in two steps, with the comparison
isomorphisms of the polarization system, is the same as pulling it back along the composite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_pulled_sections"]
theorem polarization_pullbackIso_app_pulled {R S T : Over B} (a₁ : R ⟶ S) (a₂ : S ⟶ T) (a : R ⟶ T)
    (ha : a₁ ≫ a₂ = a) (z : MarkedMapObject Y.hom R.hom n) (y : MarkedMapObject Y.hom S.hom n)
    (x : MarkedMapObject Y.hom T.hom n)
    (u₁ : z.of.obj.curve.total ⟶ y.of.obj.curve.total)
    (u₂ : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (u : z.of.obj.curve.total ⟶ x.of.obj.curve.total) (hu : u₁ ≫ u₂ = u)
    (h_pb1 : IsPullback u₁ z.of.obj.curve.toBase y.of.obj.curve.toBase a₁.left)
    (h_mark1 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u₁ = a₁.left ≫ y.of.obj.curve.marking i)
    (h_f1 : u₁ ≫ (y.of.obj.map ≫ pullback.fst _ _) = (z.of.obj.map ≫ pullback.fst _ _))
    (h_pb2 : IsPullback u₂ y.of.obj.curve.toBase x.of.obj.curve.toBase a₂.left)
    (h_mark2 : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u₂ = a₂.left ≫ x.of.obj.curve.marking i)
    (h_f2 : u₂ ≫ (x.of.obj.map ≫ pullback.fst _ _) = (y.of.obj.map ≫ pullback.fst _ _))
    (h_pb : IsPullback u z.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u = a.left ≫ x.of.obj.curve.marking i)
    (h_f : u ≫ (x.of.obj.map ≫ pullback.fst _ _) = (z.of.obj.map ≫ pullback.fst _ _))
    (w : Γ((pol.sheaf T x).obj, ⊤)) :
    (Scheme.Modules.Hom.app (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom ⊤)
        (u₁.pullbackSectionsLE (pol.sheaf S y).obj ⊤ ⊤ u₁.preimage_top.ge
          ((Scheme.Modules.Hom.app (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2).hom.hom ⊤)
            (u₂.pullbackSectionsLE (pol.sheaf T x).obj ⊤ ⊤ u₂.preimage_top.ge w))) =
      (Scheme.Modules.Hom.app (pol.pullbackIso a z x u h_pb h_mark h_f).hom.hom ⊤)
        (u.pullbackSectionsLE (pol.sheaf T x).obj ⊤ ⊤ u.preimage_top.ge w) := by
  refine (polarization_pullbackIso_app pol a₁ a₂ a ha z y x u₁ u₂ u hu h_pb1 h_mark1 h_f1 h_pb2
    h_mark2 h_f2 h_pb h_mark h_f _).trans (congrArg _ ?_)
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_comp_hom u₂ (pol.sheaf T x).obj ⊤ u₁ ⊤
    u₂.preimage_top.ge u₁.preimage_top.ge w)).trans ?_
  exact Scheme.Hom.pullbackSectionsLE_congr (u₁ ≫ u₂) (pol.sheaf T x).obj ⊤ ⊤ _ hu w

end HodgeAtoms.HilbertGraph
