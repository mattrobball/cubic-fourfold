module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

variable {B : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- Pulling back a section of the polarization which comes from a sheaf identified with the
polarization of a further base is given by the comparison along the composite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.section_formula"]
theorem polarization_section_formula {R S T : Over B} (a₁ : R ⟶ S) (a₂ : S ⟶ T) (a : R ⟶ T)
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
    {N : x.of.obj.curve.total.Modules} (η : N ≅ (pol.sheaf T x).obj)
    (w : Γ((Scheme.Modules.pullback u₂).obj N, ⊤)) :
    (Scheme.Modules.Hom.app (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom ⊤)
        (u₁.pullbackSectionsLE (pol.sheaf S y).obj ⊤ ⊤ u₁.preimage_top.ge
          ((Scheme.Modules.Hom.app ((Scheme.Modules.pullback u₂).mapIso η ≪≫
            (ObjectProperty.ι _).mapIso (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2)).hom ⊤) w)) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback u).mapIso η ≪≫
        (ObjectProperty.ι _).mapIso (pol.pullbackIso a z x u h_pb h_mark h_f)).hom ⊤)
        (cmp(u₁, u₂, hu, N) (u₁.pullbackSectionsLE _ ⊤ ⊤ u₁.preimage_top.ge w)) := by
  have h1 := polarization_pullbackIso_app pol a₁ a₂ a ha z y x u₁ u₂ u hu h_pb1 h_mark1 h_f1 h_pb2
    h_mark2 h_f2 h_pb h_mark h_f
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullback u₂).map η.hom) ⊤ w)
  have h2 := pullback_comparison_naturality u₁ u₂ u hu η.hom w
  exact h1.trans (congrArg
    (Scheme.Modules.Hom.app (pol.pullbackIso a z x u h_pb h_mark h_f).hom.hom ⊤) h2)

end HodgeAtoms.HilbertGraph
