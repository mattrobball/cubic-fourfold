module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

/-- For a closed subset `Y` of `T` with inclusion `i`, and a sheaf `G` of abelian groups on `T`,
the unit `G → i_* i⁻¹ G` is an isomorphism on stalks at points of `Y`, and the stalks of
`i_* i⁻¹ G` vanish at points outside `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.open_closed_exact_sequence.closed_pushforward_stalks"]
theorem HodgeAtoms.closed_pushforward_stalks {T : TopCat.{u}} (Y : Set T) (hY : IsClosed Y)
    (G : T.Sheaf AddCommGrpCat.{u}) :
    let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let η := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G
    (∀ y : Y, IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (i y)).map η.hom)) ∧
    (∀ x : T, x ∉ Y →
      IsZero (Presheaf.stalk ((Sheaf.pushforward AddCommGrpCat.{u} i).obj
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)).obj x)) := by
  -- The unit of the sheaf adjunction `f⁻¹ ⊣ f_*` is an isomorphism on stalks along an inducing map.
  have key : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Topology.IsInducing f)
      (G : Y.Sheaf AddCommGrpCat.{u}) (x : X),
      IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
        ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app G).hom) := by
    intro X Y f hf G x
    let B : _ ⊣ Sheaf.pushforward AddCommGrpCat.{u} f :=
      Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
        AddCommGrpCat.{u} _ _
    set A := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f with hA
    have h1 := Adjunction.unit_leftAdjointUniq_hom_app A B G
    have hiso : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
        ((Sheaf.pushforward AddCommGrpCat.{u} f).map ((A.leftAdjointUniq B).hom.app G)).hom) := by
      have h2 : IsIso ((A.leftAdjointUniq B).hom.app G) :=
        ((A.leftAdjointUniq B).app G).isIso_hom
      have h3 : IsIso ((Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((A.leftAdjointUniq B).hom.app G)) := inferInstance
      have h4 := Functor.map_isIso (Sheaf.forget AddCommGrpCat.{u} Y)
        ((Sheaf.pushforward AddCommGrpCat.{u} f).map ((A.leftAdjointUniq B).hom.app G))
      have h5 : IsIso ((Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((A.leftAdjointUniq B).hom.app G)).hom := h4
      exact Functor.map_isIso (Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)) _
    have hB : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map (B.unit.app G).hom) := by
      have e : (B.unit.app G).hom =
          (Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app G.obj ≫
          (Presheaf.pushforward AddCommGrpCat.{u} f).map
            (toSheafify (Opens.grothendieckTopology X)
              ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj)) := rfl
      have nat : ∀ {P Q : X.Presheaf AddCommGrpCat.{u}} (ψ : P ⟶ Q),
          (Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
              ((Presheaf.pushforward AddCommGrpCat.{u} f).map ψ) ≫
            Q.stalkPushforward AddCommGrpCat.{u} f x =
          P.stalkPushforward AddCommGrpCat.{u} f x ≫
            (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ := by
        intro P Q ψ
        apply Presheaf.stalk_hom_ext
        intro U hU
        erw [← Category.assoc, Presheaf.stalkFunctor_map_germ, Category.assoc,
          Presheaf.stalkPushforward_germ, ← Category.assoc, Presheaf.stalkPushforward_germ,
          Presheaf.stalkFunctor_map_germ]
        rfl
      have hP := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        (C := AddCommGrpCat.{u}) hf ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj) x
      have hS := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
        (C := AddCommGrpCat.{u}) hf
        (sheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj)) x
      have hT := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
        ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj)
      have h6 : IsIso (Presheaf.stalkPullbackHom AddCommGrpCat.{u} f G.obj x) :=
        (Presheaf.stalkPullbackIso AddCommGrpCat.{u} f G.obj x).isIso_hom
      have h8 : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app G.obj)) :=
        @IsIso.of_isIso_comp_right _ _ _ _ _ _
          (((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj).stalkPushforward
            AddCommGrpCat.{u} f x) hP h6
      have h9 : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((Presheaf.pushforward AddCommGrpCat.{u} f).map
            (toSheafify (Opens.grothendieckTopology X)
              ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj)))) := by
        have h11 := nat (toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj))
        have h10 : IsIso (((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj).stalkPushforward
            AddCommGrpCat.{u} f x ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              (toSheafify (Opens.grothendieckTopology X)
                ((Presheaf.pullback AddCommGrpCat.{u} f).obj G.obj))) :=
          @IsIso.comp_isIso _ _ _ _ _ _ _ hP hT
        exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hS h10 h11
      rw [e]
      erw [Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h8 h9
    rw [← h1] at hB
    have hcomp : (Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
        (A.unit.app G ≫
          (Sheaf.pushforward AddCommGrpCat.{u} f).map ((A.leftAdjointUniq B).hom.app G)).hom =
        (Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map (A.unit.app G).hom ≫
        (Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((Sheaf.pushforward AddCommGrpCat.{u} f).map ((A.leftAdjointUniq B).hom.app G)).hom := by
      rw [← Functor.map_comp]
      rfl
    rw [hcomp] at hB
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hiso hB
  intro i η
  refine ⟨?_, ?_⟩
  · intro y
    exact key i Topology.IsInducing.subtypeVal G y
  · intro x hx
    rw [IsZero.iff_id_eq_zero]
    apply Presheaf.stalk_hom_ext
    intro U hxU
    let V : Opens T := ⟨Yᶜ, hY.isOpen_compl⟩
    have hxV : x ∈ U ⊓ V := ⟨hxU, hx⟩
    have hbot : (Opens.map i).obj (U ⊓ V) = ⊥ := by
      ext z
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hz.2 z.2
    have ht : IsTerminal (((Sheaf.pushforward AddCommGrpCat.{u} i).obj
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)).obj.obj (op (U ⊓ V))) :=
      Sheaf.isTerminalOfEqEmpty ((Sheaf.pullback AddCommGrpCat.{u} i).obj G) hbot
    have hz := ht.isZero
    rw [Category.comp_id, comp_zero]
    rw [←Presheaf.germ_res ((Sheaf.pushforward AddCommGrpCat.{u} i).obj
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)).obj (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hxV,
      hz.eq_of_src (Presheaf.germ _ (U ⊓ V) x hxV) 0]
    exact comp_zero
