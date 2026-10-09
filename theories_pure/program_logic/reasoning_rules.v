(* reasoning_rules.v *)
(* This file is originally part of Hazel (program_logic/reasoning_rules.v),
   and it is now part of Ficus.

   Copyright (C) 2020-2024 Paulo Emílio de Vilhena and François Pottier
   SPDX-License-Identifier: LGPL-3.0-or-later

   Ficus is free software: you can redistribute it and/or modify it under
   the terms of the GNU Lesser General Public License as published by the
   Free Software Foundation, either version 3 of the License, or (at your
   option) any later version.

   Ficus is distributed in the hope that it will be useful, but WITHOUT ANY
   WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS
   FOR A PARTICULAR PURPOSE. See the GNU Lesser General Public License for
   more details.

   You should have received a copy of the GNU Lesser General Public License
   along with Ficus. If not, see <https://www.gnu.org/licenses/>. *)

From pureficus.program_logic Require Export protocols weakest_precondition
                                        ectx_rules
                                        basic_reasoning_rules state_reasoning
                                        shallow_handler_reasoning tactics
                                        deep_handler_reasoning
                                        tagged_protocols.
